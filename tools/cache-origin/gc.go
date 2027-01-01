// Copyright (c) 2026 Erik Demaine. Released under the Apache 2.0 license.

//go:build linux

package main

import (
	"bufio"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"sort"
	"strings"
	"time"
)

const maxPinFile = 1 << 20

type gcReport struct {
	ExpiredMappings []string `json:"expired_mappings"`
	PinnedMappings  []string `json:"pinned_mappings,omitempty"`
	DeleteArtifacts []string `json:"delete_artifacts"`
	DeleteStaging   []string `json:"delete_staging"`
	DeletedBytes    int64    `json:"deleted_bytes"`
	Applied         bool     `json:"applied"`
}

func parsePinnedRevisions(r io.Reader) (map[string]bool, error) {
	pinned := map[string]bool{}
	limited := io.LimitReader(r, maxPinFile+1)
	data, err := io.ReadAll(limited)
	if err != nil {
		return nil, err
	}
	if len(data) > maxPinFile {
		return nil, fmt.Errorf("pin file exceeds %d bytes", maxPinFile)
	}
	scanner := bufio.NewScanner(strings.NewReader(string(data)))
	for lineNo := 1; scanner.Scan(); lineNo++ {
		line := scanner.Text()
		if cut := strings.IndexByte(line, '#'); cut >= 0 {
			line = line[:cut]
		}
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		if !revisionID.MatchString(line) {
			return nil, fmt.Errorf("pin file line %d: invalid commit revision %q", lineNo, line)
		}
		pinned[line] = true
	}
	if err := scanner.Err(); err != nil {
		return nil, err
	}
	return pinned, nil
}

func loadPinnedRevisions(pinPath string) (map[string]bool, error) {
	info, err := os.Lstat(pinPath)
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("pin file %q must be a regular file", pinPath)
	}
	if info.Size() > maxPinFile {
		return nil, fmt.Errorf("pin file %q exceeds %d bytes", pinPath, maxPinFile)
	}
	f, err := os.Open(pinPath)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	return parsePinnedRevisions(f)
}

func mappingRevision(key string) string {
	return strings.TrimSuffix(path.Base(key), ".jsonl")
}

func (s *store) collect(retain time.Duration, apply bool, lockWait time.Duration) (gcReport, error) {
	return s.collectPinned(retain, apply, lockWait, nil)
}

func (s *store) collectPinned(retain time.Duration, apply bool, lockWait time.Duration, pinnedRevs map[string]bool) (gcReport, error) {
	report := gcReport{Applied: apply}
	if retain <= 0 {
		return report, fmt.Errorf("retention must be positive")
	}
	unlock, err := s.lockWithWait(lockWait)
	if err != nil {
		return report, err
	}
	defer unlock()
	objects, directories, err := s.scanPublic()
	if err != nil {
		return report, err
	}
	s.pruneDigestCache(objects)
	// Preserve one latest publication across ALL toolchains, including idle periods.
	// Identical retries keep their original mtime, so they cannot become latest.
	latest := ""
	for key, modified := range objects {
		if mappingKey.MatchString(key) && (latest == "" || modified.After(objects[latest]) || modified.Equal(objects[latest]) && key > latest) {
			latest = key
		}
	}
	staging, err := fs.ReadDir(s.root.FS(), "staging")
	if err != nil {
		return report, err
	}
	for _, d := range staging {
		if !d.IsDir() || !stagingID.MatchString(d.Name()) {
			return report, fmt.Errorf("unexpected staging entry")
		}
		if err := s.safeDirectory("staging/"+d.Name(), true); err != nil {
			return report, err
		}
		info, err := d.Info()
		if err != nil {
			return report, err
		}
		if s.now().Sub(info.ModTime()) >= 24*time.Hour {
			report.DeleteStaging = append(report.DeleteStaging, "staging/"+d.Name())
		}
	}
	// Validate ALL mappings before deleting anything, even
	// expired mappings. Unknown formats or a missing artifact stop the entire pass.
	marked := map[string]bool{}
	for key, modified := range objects {
		if !mappingKey.MatchString(key) {
			continue
		}
		if modified.After(s.now()) {
			return report, fmt.Errorf("mapping timestamp is in the future")
		}
		b, err := s.read("public/"+key, maxMapping)
		if err != nil {
			return report, err
		}
		refs, err := references(b)
		if err != nil {
			return report, fmt.Errorf("%s: %w", key, err)
		}
		pinned := len(pinnedRevs) > 0 && pinnedRevs[mappingRevision(key)]
		expired := key != latest && !pinned && s.now().Sub(modified) >= retain
		for ref := range refs {
			if _, ok := objects[ref]; !ok {
				return report, fmt.Errorf("missing artifact %s", ref)
			}
			if !expired {
				marked[ref] = true
			}
		}
		if pinned {
			report.PinnedMappings = append(report.PinnedMappings, key)
		}
		if expired {
			report.ExpiredMappings = append(report.ExpiredMappings, key)
		}
	}
	for key := range objects {
		if strings.HasPrefix(key, artifactPrefix) && !marked[key] {
			report.DeleteArtifacts = append(report.DeleteArtifacts, key)
		}
	}
	sort.Strings(report.ExpiredMappings)
	sort.Strings(report.PinnedMappings)
	sort.Strings(report.DeleteArtifacts)
	if !apply {
		return report, nil
	}
	for _, dir := range report.DeleteStaging {
		if err := s.root.RemoveAll(dir); err != nil {
			return report, err
		}
	}
	for _, key := range append(report.ExpiredMappings, report.DeleteArtifacts...) {
		info, err := s.root.Stat("public/" + key)
		if err != nil {
			return report, err
		}
		if err := s.root.Remove("public/" + key); err != nil {
			return report, err
		}
		s.evictPublicDigest(key)
		// Count removed public payloads, not staging files, directory blocks,
		// logical references or filesystem free-space changes.
		report.DeletedBytes += info.Size()
		if err := s.syncDir(path.Dir("public/" + key)); err != nil {
			return report, err
		}
	}
	return report, s.pruneDirectories(directories)
}
