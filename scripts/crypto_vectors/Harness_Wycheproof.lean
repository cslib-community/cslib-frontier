import Lean.Data.Json
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
import CslibFrontier.Crypto.Primitives.ByteString.Xor
import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Canright
import CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20
import CslibFrontier.Crypto.Primitives.MAC.Poly1305
import CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305
import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
import CslibFrontier.Crypto.Protocols.AEAD.Chunked.C2SP
import CslibFrontier.Crypto.Protocols.Scrypt.ROMix
import CslibFrontier.Crypto.Primitives.Curves.Curve25519
import CslibFrontier.Crypto.Primitives.Curves.Ed25519
import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
import CslibFrontier.Crypto.Primitives.Curves.P256
import CslibFrontier.Crypto.Primitives.Curves.P384
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.X25519Group
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.P256Group

open Cslib.Crypto Lean

namespace WycheproofHarness

def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

def parseHex (s : String) : List Byte :=
  let rec go : List Char → List Byte → List Byte
    | a :: b :: rest, acc =>
      let v := hexNibble a * 16 + hexNibble b
      go rest (⟨v % 256, Nat.mod_lt _ (by decide)⟩ :: acc)
    | _, acc => acc.reverse
  go s.toList []

def toHex (bs : List Byte) : String :=
  let digits : Array Char := "0123456789abcdef".toList.toArray
  String.ofList <| bs.flatMap fun b => [digits[b.val / 16]!, digits[b.val % 16]!]

def arrToFB {n : Nat} (a : Array Byte) : FixedBytes n :=
  fun i => a.getD i.val 0

def jStr (j : Json) (k : String) (d : String := "") : String :=
  (j.getObjValAs? String k).toOption.getD d

def jNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  (j.getObjValAs? Nat k).toOption.getD d

def jArr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a
  | _ => #[]

def jStrArr (j : Json) (k : String) : List String :=
  (jArr j k).toList.filterMap fun x => x.getStr?.toOption

structure FailureRecord where
  suite : String
  tcId : Nat
  result : String
  flags : List String
  comment : String
  leanFile : String
  leanDecl : String
  inputSummary : String
  expected : String
  actual : String

def FailureRecord.toJson (r : FailureRecord) : Json :=
  Json.mkObj [
    ("suite", .str r.suite),
    ("tcId", .num r.tcId),
    ("result", .str r.result),
    ("flags", Json.arr (r.flags.map Json.str).toArray),
    ("comment", .str r.comment),
    ("lean_file", .str r.leanFile),
    ("lean_decl", .str r.leanDecl),
    ("input", .str r.inputSummary),
    ("expected", .str r.expected),
    ("actual", .str r.actual)
  ]

structure SuiteReport where
  primitive : String
  suite : String
  vectorsRun : Nat := 0
  validPass : Nat := 0
  invalidPass : Nat := 0
  acceptablePass : Nat := 0
  skipped : Nat := 0
  failures : Array FailureRecord := #[]
  notes : String := ""
  elapsedMs : Nat := 0

def SuiteReport.toJson (r : SuiteReport) : Json :=
  Json.mkObj [
    ("primitive", .str r.primitive),
    ("suite", .str r.suite),
    ("vectors_run", .num r.vectorsRun),
    ("valid_pass", .num r.validPass),
    ("invalid_pass", .num r.invalidPass),
    ("acceptable_pass", .num r.acceptablePass),
    ("skipped", .num r.skipped),
    ("failure_count", .num r.failures.size),
    ("elapsed_ms", .num r.elapsedMs),
    ("notes", .str r.notes),
    ("failures", Json.arr (r.failures.map FailureRecord.toJson))
  ]

def readJsonFile (path : String) : IO Json := do
  let raw ← IO.FS.readFile path
  match Json.parse raw with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"JSON parse error in {path}: {e}"

/-! ### 1. ChaCha20-Poly1305 (`chacha20_poly1305_test.json`) -/
def runChaCha20Poly1305 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/chacha20_poly1305_test.json"
  let mut rep : SuiteReport := {
    primitive := "ChaCha20-Poly1305"
    suite := "chacha20_poly1305_test.json"
    notes := "9 invalid non-96-bit IV vectors rejected at FixedBytes 12 type boundary"
  }
  for g in jArr j "testGroups" do
    let keyBits := jNat g "keySize"
    let ivBits := jNat g "ivSize"
    let tagBits := jNat g "tagSize"
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let keyBs := parseHex (jStr tv "key")
      let ivBs := parseHex (jStr tv "iv")
      let aadBs := parseHex (jStr tv "aad")
      let msgBs := parseHex (jStr tv "msg")
      let ctBs := parseHex (jStr tv "ct")
      let tagBs := parseHex (jStr tv "tag")
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if keyBits != 256 || ivBits != 96 || tagBits != 128 ||
          keyBs.length != 32 || ivBs.length != 12 || tagBs.length != 16 then
        if res == "invalid" then
          rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean",
            leanDecl := "Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open",
            inputSummary := s!"keyLen={keyBs.length} ivLen={ivBs.length} tagLen={tagBs.length}",
            expected := "valid", actual := "length_rejected"
          } }
      else
        let kArr := keyBs.toArray
        let ivArr := ivBs.toArray
        let tagArr := tagBs.toArray
        let kFB : FixedBytes 32 := arrToFB kArr
        let ivFB : FixedBytes 12 := arrToFB ivArr
        let tagFB : FixedBytes 16 := arrToFB tagArr
        let opened := ChaCha20Poly1305.chacha20Poly1305Open kFB ivFB aadBs ⟨ctBs, tagFB⟩
        if res == "valid" then
          let sealed := ChaCha20Poly1305.chacha20Poly1305Seal kFB ivFB aadBs msgBs
          let sealTag := sealed.tag.toList
          if sealed.ciphertext == ctBs && sealTag == tagBs && opened == some msgBs then
            rep := { rep with validPass := rep.validPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean",
              leanDecl := "Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Seal",
              inputSummary := s!"msgLen={msgBs.length} aadLen={aadBs.length}",
              expected := s!"ct={toHex ctBs} tag={toHex tagBs}",
              actual :=
                s!"ct={toHex sealed.ciphertext} tag={toHex sealTag} openSome={opened.isSome}"
            } }
        else if res == "invalid" then
          if opened.isNone then
            rep := { rep with invalidPass := rep.invalidPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean",
              leanDecl := "Cslib.Crypto.ChaCha20Poly1305.chacha20Poly1305Open",
              inputSummary := s!"ctLen={ctBs.length} aadLen={aadBs.length}",
              expected := "none", actual := s!"some({opened.getD [] |>.length} bytes)"
            } }
        else
          rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 2. ChaCha20-IETF Counter Boundary (`chacha20_counter_test.json`) -/
def runChaCha20Counter (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/chacha20_counter_test.json"
  let mut rep : SuiteReport := {
    primitive := "ChaCha20-IETF"
    suite := "chacha20_counter_test.json"
    notes :=
      "ChaCha20-IETF group (14 vectors); XChaCha20 group (28 vectors) skipped as unimplemented"
  }
  for g in jArr j "testGroups" do
    let alg := jStr g "algorithm"
    if alg != "ChaCha20-IETF" then
      rep := { rep with skipped := rep.skipped + (jArr g "tests").size }
    else
      for tv in jArr g "tests" do
        let tcId := jNat tv "tcId"
        let res := jStr tv "result"
        let flags := jStrArr tv "flags"
        let comment := jStr tv "comment"
        let keyArr := (parseHex (jStr tv "key")).toArray
        let ivArr := (parseHex (jStr tv "iv")).toArray
        let ctr := bytesToNatLE (parseHex (jStr tv "initialCounter"))
        let msgBs := parseHex (jStr tv "msg")
        let ctBs := parseHex (jStr tv "ct")
        let kFB : FixedBytes 32 := arrToFB keyArr
        let ivFB : FixedBytes 12 := arrToFB ivArr
        let out := ChaCha20.chacha20Encrypt kFB ctr ivFB msgBs
        rep := { rep with vectorsRun := rep.vectorsRun + 1 }
        if res == "valid" then
          if out == ctBs then
            rep := { rep with validPass := rep.validPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/StreamCipher/ChaCha20.lean",
              leanDecl := "Cslib.Crypto.ChaCha20.chacha20Encrypt",
              inputSummary := s!"ctr={ctr} msgLen={msgBs.length}",
              expected := toHex ctBs, actual := toHex out
            } }
        else if res == "invalid" then
          -- Total function chacha20Encrypt returns List Byte and wraps counter mod 2^32
          -- instead of rejecting overflow.
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/StreamCipher/ChaCha20.lean",
            leanDecl := "Cslib.Crypto.ChaCha20.chacha20Encrypt",
            inputSummary := s!"ctr={ctr} (0x{jStr tv "initialCounter"}) msgLen={msgBs.length}",
            expected :=
              "reject_counter_overflow (RFC 8439 §2.4 forbids 32-bit counter wraparound)",
            actual :=
              s!"silently_wrapped_and_encrypted ({out.length} bytes, head16={toHex (out.take 16)})"
          } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 3. AES-GCM-SIV (`aes_gcm_siv_test.json`) -/
def runAesGcmSiv (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/aes_gcm_siv_test.json"
  let mut rep : SuiteReport := {
    primitive := "AES-GCM-SIV"
    suite := "aes_gcm_siv_test.json"
    notes :=
      "Uses canonical gcmSivDeriveKeys128/256, gcmSivTagInput, AES.aes128/256Encrypt, " ++
      "gcmSivCtrEncrypt with IO-eager Array materialization between FixedBytes stages"
  }
  for g in jArr j "testGroups" do
    let keyBits := jNat g "keySize"
    let ivBits := jNat g "ivSize"
    let tagBits := jNat g "tagSize"
    if keyBits != 128 && keyBits != 256 then
      rep := { rep with skipped := rep.skipped + (jArr g "tests").size }
    else
      let expKeyLen := if keyBits == 128 then 16 else 32
      let leanDecl :=
        if keyBits == 128 then
          "Cslib.Crypto.Protocols.AEAD.Committing.aes128GcmSivCipher"
        else
          "Cslib.Crypto.Protocols.AEAD.Committing.aes256GcmSivCipher"
      for tv in jArr g "tests" do
        let tcId := jNat tv "tcId"
        let res := jStr tv "result"
        let flags := jStrArr tv "flags"
        let comment := jStr tv "comment"
        let keyBs := parseHex (jStr tv "key")
        let ivBs := parseHex (jStr tv "iv")
        let aadBs := parseHex (jStr tv "aad")
        let msgBs := parseHex (jStr tv "msg")
        let ctBs := parseHex (jStr tv "ct")
        let tagBs := parseHex (jStr tv "tag")
        rep := { rep with vectorsRun := rep.vectorsRun + 1 }
        if ivBits != 96 || tagBits != 128 ||
            keyBs.length != expKeyLen || ivBs.length != 12 || tagBs.length != 16 then
          if res == "invalid" then
            rep := { rep with invalidPass := rep.invalidPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
              leanDecl,
              inputSummary :=
                s!"keyLen={keyBs.length} ivLen={ivBs.length} tagLen={tagBs.length}",
              expected := "valid", actual := "length_rejected"
            } }
        else
          let keyArr := keyBs.toArray
          let ivFB : FixedBytes 12 := arrToFB ivBs.toArray
          let tagInFB : FixedBytes 16 := arrToFB tagBs.toArray
          if keyBits == 128 then
            let kFB : FixedBytes 16 := arrToFB keyArr
            let (ak0, ek0) :=
              Protocols.AEAD.Committing.gcmSivDeriveKeys128 AES.aes128Encrypt kFB ivFB
            let ak : FixedBytes 16 := arrToFB (Array.ofFn ak0)
            let ek : FixedBytes 16 := arrToFB (Array.ofFn ek0)
            if res == "valid" then
              let tiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs msgBs)
              let tagArr : Array Byte := Array.ofFn (AES.aes128Encrypt ek (arrToFB tiArr))
              let encCt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes128Encrypt ek (arrToFB tagArr) msgBs
              let decPt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes128Encrypt ek tagInFB ctBs
              let decTiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs decPt)
              let decTagArr : Array Byte := Array.ofFn (AES.aes128Encrypt ek (arrToFB decTiArr))
              if encCt == ctBs && tagArr.toList == tagBs &&
                  decPt == msgBs && decTagArr.toList == tagBs then
                rep := { rep with validPass := rep.validPass + 1 }
              else
                rep := { rep with failures := rep.failures.push {
                  suite := rep.suite, tcId, result := res, flags, comment,
                  leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
                  leanDecl,
                  inputSummary :=
                    s!"keyBits=128 msgLen={msgBs.length} aadLen={aadBs.length}",
                  expected := s!"ct={toHex ctBs} tag={toHex tagBs}",
                  actual := s!"ct={toHex encCt} tag={toHex tagArr.toList}"
                } }
            else
              let decPt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes128Encrypt ek tagInFB ctBs
              let decTiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs decPt)
              let decTagArr : Array Byte := Array.ofFn (AES.aes128Encrypt ek (arrToFB decTiArr))
              if decTagArr.toList != tagBs then
                rep := { rep with invalidPass := rep.invalidPass + 1 }
              else
                rep := { rep with failures := rep.failures.push {
                  suite := rep.suite, tcId, result := res, flags, comment,
                  leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
                  leanDecl,
                  inputSummary :=
                    s!"keyBits=128 ctLen={ctBs.length} aadLen={aadBs.length}",
                  expected := "reject (tag mismatch)", actual := "accepted"
                } }
          else
            let kFB : FixedBytes 32 := arrToFB keyArr
            let (ak0, ek0) :=
              Protocols.AEAD.Committing.gcmSivDeriveKeys256 AES.aes256Encrypt kFB ivFB
            let ak : FixedBytes 16 := arrToFB (Array.ofFn ak0)
            let ek : FixedBytes 32 := arrToFB (Array.ofFn ek0)
            if res == "valid" then
              let tiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs msgBs)
              let tagArr : Array Byte := Array.ofFn (AES.aes256Encrypt ek (arrToFB tiArr))
              let encCt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes256Encrypt ek (arrToFB tagArr) msgBs
              let decPt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes256Encrypt ek tagInFB ctBs
              let decTiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs decPt)
              let decTagArr : Array Byte := Array.ofFn (AES.aes256Encrypt ek (arrToFB decTiArr))
              if encCt == ctBs && tagArr.toList == tagBs &&
                  decPt == msgBs && decTagArr.toList == tagBs then
                rep := { rep with validPass := rep.validPass + 1 }
              else
                rep := { rep with failures := rep.failures.push {
                  suite := rep.suite, tcId, result := res, flags, comment,
                  leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
                  leanDecl,
                  inputSummary :=
                    s!"keyBits=256 msgLen={msgBs.length} aadLen={aadBs.length}",
                  expected := s!"ct={toHex ctBs} tag={toHex tagBs}",
                  actual := s!"ct={toHex encCt} tag={toHex tagArr.toList}"
                } }
            else
              let decPt := Protocols.AEAD.Committing.gcmSivCtrEncrypt
                AES.aes256Encrypt ek tagInFB ctBs
              let decTiArr : Array Byte :=
                Array.ofFn (Protocols.AEAD.Committing.gcmSivTagInput ak ivFB aadBs decPt)
              let decTagArr : Array Byte := Array.ofFn (AES.aes256Encrypt ek (arrToFB decTiArr))
              if decTagArr.toList != tagBs then
                rep := { rep with invalidPass := rep.invalidPass + 1 }
              else
                rep := { rep with failures := rep.failures.push {
                  suite := rep.suite, tcId, result := res, flags, comment,
                  leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
                  leanDecl,
                  inputSummary :=
                    s!"keyBits=256 ctLen={ctBs.length} aadLen={aadBs.length}",
                  expected := "reject (tag mismatch)", actual := "accepted"
                } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 4. HMAC-SHA256 and HMAC-SHA512 -/
def runHmac (vdir fn prim decl : String)
    (hmacFn : List Byte → List Byte → List Byte) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/{fn}"
  let mut rep : SuiteReport := { primitive := prim, suite := fn }
  for g in jArr j "testGroups" do
    let tagBytes := (jNat g "tagSize") / 8
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let keyBs := parseHex (jStr tv "key")
      let msgBs := parseHex (jStr tv "msg")
      let tagBs := parseHex (jStr tv "tag")
      let full := hmacFn keyBs msgBs
      let ok := tagBs.length == tagBytes && full.take tagBytes == tagBs
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if ok then rep := { rep with validPass := rep.validPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := fn, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/Hash/HMAC.lean",
          leanDecl := decl,
          inputSummary := s!"keyLen={keyBs.length} msgLen={msgBs.length} tagBytes={tagBytes}",
          expected := toHex tagBs, actual := toHex (full.take tagBytes)
        } }
      else if res == "invalid" then
        if !ok then rep := { rep with invalidPass := rep.invalidPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := fn, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/Hash/HMAC.lean",
          leanDecl := decl,
          inputSummary := s!"keyLen={keyBs.length} msgLen={msgBs.length} tagBytes={tagBytes}",
          expected := "reject", actual := "accepted"
        } }
      else
        rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 5. HKDF-SHA256 and HKDF-SHA512 -/
def runHkdf (vdir fn prim decl : String)
    (hkdfFn : List Byte → List Byte → List Byte → Nat → Option (List Byte)) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/{fn}"
  let mut rep : SuiteReport := { primitive := prim, suite := fn }
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let ikmBs := parseHex (jStr tv "ikm")
      let saltBs := parseHex (jStr tv "salt")
      let infoBs := parseHex (jStr tv "info")
      let size := jNat tv "size"
      let okmBs := parseHex (jStr tv "okm")
      let out := hkdfFn saltBs ikmBs infoBs size
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if out == some okmBs then rep := { rep with validPass := rep.validPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := fn, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean",
          leanDecl := decl,
          inputSummary :=
            s!"saltLen={saltBs.length} ikmLen={ikmBs.length} infoLen={infoBs.length} size={size}",
          expected := s!"some({toHex (okmBs.take 32)}...)",
          actual := match out with | none => "none" | some b => s!"some({toHex (b.take 32)}...)"
        } }
      else if res == "invalid" then
        if out.isNone then rep := { rep with invalidPass := rep.invalidPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := fn, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean",
          leanDecl := decl,
          inputSummary := s!"size={size}",
          expected := "none", actual := "some(...)"
        } }
      else
        rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 6. PBKDF2-HMAC-SHA256 (`pbkdf2_hmacsha256_test.json`) -/
def runPbkdf2Sha256 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/pbkdf2_hmacsha256_test.json"
  let mut rep : SuiteReport := {
    primitive := "PBKDF2-HMAC-SHA256"
    suite := "pbkdf2_hmacsha256_test.json"
  }
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let pwBs := parseHex (jStr tv "password")
      let saltBs := parseHex (jStr tv "salt")
      let c := jNat tv "iterationCount"
      let dkLen := jNat tv "dkLen"
      let dkBs := parseHex (jStr tv "dk")
      let out := Protocols.Scrypt.pbkdf2HMACSHA256 pwBs saltBs c dkLen
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if out == some dkBs then rep := { rep with validPass := rep.validPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := rep.suite, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean",
          leanDecl := "Cslib.Crypto.Protocols.Scrypt.pbkdf2HMACSHA256",
          inputSummary := s!"pwLen={pwBs.length} saltLen={saltBs.length} c={c} dkLen={dkLen}",
          expected := s!"some({toHex dkBs})",
          actual := match out with | none => "none" | some b => s!"some({toHex b})"
        } }
      else if res == "invalid" then
        if out != some dkBs then rep := { rep with invalidPass := rep.invalidPass + 1 }
        else rep := { rep with failures := rep.failures.push {
          suite := rep.suite, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean",
          leanDecl := "Cslib.Crypto.Protocols.Scrypt.pbkdf2HMACSHA256",
          inputSummary := s!"pwLen={pwBs.length} saltLen={saltBs.length} c={c} dkLen={dkLen}",
          expected := "none or mismatch",
          actual := s!"some({toHex dkBs})"
        } }
      else
        rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 7. Ed25519 (`ed25519_test.json`) - ALL 4 EdDSABUFF policies! -/
def runEd25519 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/ed25519_test.json"
  let mut rep : SuiteReport := { primitive := "Ed25519", suite := "ed25519_test.json" }
  let mut accCof := 0
  let mut accCfl := 0
  let mut accStrict := 0
  let mut accNonCanon := 0
  let mut cflValidFail := 0
  let mut strictValidFail := 0
  let mut cflInvAccept := 0
  let mut strictInvAccept := 0
  for g in jArr j "testGroups" do
    let pkObj := (g.getObjVal? "publicKey").toOption.getD Json.null
    let pkBs := parseHex (jStr pkObj "pk")
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let msgBs := parseHex (jStr tv "msg")
      let sigBs := parseHex (jStr tv "sig")
      let vCof := Ed25519.verify pkBs msgBs sigBs
      let vCfl := Protocols.EdDSABUFF.verifyCofactorless pkBs msgBs sigBs
      let vStrict := Protocols.EdDSABUFF.verifyStrict pkBs msgBs sigBs
      let vNC := Protocols.EdDSABUFF.verifyNonCanonicalS pkBs msgBs sigBs
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if !vCfl then cflValidFail := cflValidFail + 1
        if !vStrict then strictValidFail := strictValidFail + 1
        if vCof then
          rep := { rep with validPass := rep.validPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/Ed25519.lean",
            leanDecl := "Cslib.Crypto.Ed25519.verify",
            inputSummary := s!"pk={toHex pkBs} msgLen={msgBs.length} sigLen={sigBs.length}",
            expected := "true",
            actual := s!"cof={vCof} cfl={vCfl} strict={vStrict} nonCanonS={vNC}"
          } }
      else if res == "invalid" then
        if vCfl then cflInvAccept := cflInvAccept + 1
        if vStrict then strictInvAccept := strictInvAccept + 1
        if !vCof then
          rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/Ed25519.lean",
            leanDecl := "Cslib.Crypto.Ed25519.verify",
            inputSummary := s!"pk={toHex pkBs} msgLen={msgBs.length} sig={toHex sigBs}",
            expected := "false",
            actual := s!"cof={vCof} cfl={vCfl} strict={vStrict} nonCanonS={vNC}"
          } }
      else
        -- acceptable
        if vCof then accCof := accCof + 1
        if vCfl then accCfl := accCfl + 1
        if vStrict then accStrict := accStrict + 1
        if vNC then accNonCanon := accNonCanon + 1
        rep := { rep with acceptablePass := rep.acceptablePass + 1 }
  let t1 ← IO.monoMsNow
  pure { rep with
    elapsedMs := t1 - t0
    notes :=
      s!"acceptable_accepts(of 29): cof={accCof}, cfl={accCfl}, " ++
      s!"strict={accStrict}, nonCanonS={accNonCanon}; " ++
      s!"valid_fail: cfl={cflValidFail}, strict={strictValidFail}; " ++
      s!"invalid_accept: cfl={cflInvAccept}, strict={strictInvAccept}"
  }

/-! ### 8. X25519 (`x25519_test.json`) -/
def runX25519 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/x25519_test.json"
  let mut rep : SuiteReport := { primitive := "X25519", suite := "x25519_test.json" }
  let mut zeroFlagged := 0
  let mut zeroRejectedByNominal := 0
  let mut nonZeroRejectedByNominal := 0
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let privBs := parseHex (jStr tv "private")
      let pubBs := parseHex (jStr tv "public")
      let sharedBs := parseHex (jStr tv "shared")
      let out := Curve25519.x25519 privBs pubBs
      let hasZeroFlag := flags.contains "ZeroSharedSecret"
      if hasZeroFlag then zeroFlagged := zeroFlagged + 1
      let nomOut :=
        Protocols.KEM.HybridCombiner.Concrete.x25519NominalGroup.elementToSharedSecret
          (arrToFB out.toArray)
      if hasZeroFlag && nomOut.isNone then zeroRejectedByNominal := zeroRejectedByNominal + 1
      if !hasZeroFlag && nomOut.isNone then
        nonZeroRejectedByNominal := nonZeroRejectedByNominal + 1
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if out == sharedBs then
        if res == "valid" then rep := { rep with validPass := rep.validPass + 1 }
        else if res == "acceptable" then
          rep := { rep with acceptablePass := rep.acceptablePass + 1 }
        else rep := { rep with invalidPass := rep.invalidPass + 1 }
      else
        rep := { rep with failures := rep.failures.push {
          suite := rep.suite, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Primitives/Curves/Curve25519.lean",
          leanDecl := "Cslib.Crypto.Curve25519.x25519",
          inputSummary := s!"priv={toHex privBs} pub={toHex pubBs}",
          expected := toHex sharedBs, actual := toHex out
        } }
  let t1 ← IO.monoMsNow
  pure { rep with
    elapsedMs := t1 - t0
    notes :=
      s!"x25519NominalGroup.elementToSharedSecret rejected " ++
      s!"{zeroRejectedByNominal}/{zeroFlagged} ZeroSharedSecret vectors " ++
      s!"(nonzero false rejections: {nonZeroRejectedByNominal})"
  }

/-! ### 9. ECDH P-256 (`ecdh_secp256r1_ecpoint_test.json`) -/
def runEcdhP256 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/ecdh_secp256r1_ecpoint_test.json"
  let mut rep : SuiteReport := {
    primitive := "ECDH-P256 (SEC1)"
    suite := "ecdh_secp256r1_ecpoint_test.json"
  }
  let mut strictUncompRejectAcc := 0
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let privNat := os2ip (parseHex (jStr tv "private"))
      let pubBs := parseHex (jStr tv "public")
      let sharedBs := parseHex (jStr tv "shared")
      let dec := P256.decodeSEC1 pubBs
      let strictDec := Protocols.KEM.HybridCombiner.Concrete.deserializeP256Element pubBs
      if res == "acceptable" && strictDec.isNone then
        strictUncompRejectAcc := strictUncompRejectAcc + 1
      let computed : Option (List Byte) := do
        let pt ← dec
        if pt == 0 then none
        let raw ← P256.rawSmul privNat (P256.toRaw pt)
        some (natToFixedBytesBE 32 raw.x).toList
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if computed == some sharedBs then
          rep := { rep with validPass := rep.validPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P256.lean",
            leanDecl := "Cslib.Crypto.P256.decodeSEC1 / rawSmul",
            inputSummary := s!"pubLen={pubBs.length} privHex={jStr tv "private"}",
            expected := toHex sharedBs,
            actual := match computed with | none => "none" | some b => toHex b
          } }
      else if res == "invalid" then
        if computed.isNone then
          rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P256.lean",
            leanDecl := "Cslib.Crypto.P256.decodeSEC1",
            inputSummary := s!"pub={toHex pubBs}",
            expected := "none",
            actual := match computed with | none => "none" | some b => s!"some({toHex b})"
          } }
      else
        -- acceptable (compressed public key)
        if computed == some sharedBs then
          rep := { rep with acceptablePass := rep.acceptablePass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P256.lean",
            leanDecl := "Cslib.Crypto.P256.decodeSEC1 / rawSmul",
            inputSummary := s!"pub={toHex pubBs}",
            expected := toHex sharedBs,
            actual := match computed with | none => "none" | some b => toHex b
          } }
  let t1 ← IO.monoMsNow
  pure { rep with
    elapsedMs := t1 - t0
    notes :=
      "P256.decodeSEC1 accepts valid compressed point; strict uncompressed " ++
      s!"deserializeP256Element rejects {strictUncompRejectAcc} compressed acceptable vector"
  }

/-! ### 10. ECDH P-384 (`ecdh_secp384r1_ecpoint_test.json`) -/
def runEcdhP384 (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/ecdh_secp384r1_ecpoint_test.json"
  let mut rep : SuiteReport := {
    primitive := "ECDH-P384 (SEC1)"
    suite := "ecdh_secp384r1_ecpoint_test.json"
  }
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let privNat := os2ip (parseHex (jStr tv "private"))
      let pubBs := parseHex (jStr tv "public")
      let sharedBs := parseHex (jStr tv "shared")
      let dec := P384.decodeSEC1 pubBs
      let computed : Option (List Byte) := do
        let pt ← dec
        if pt == 0 then none
        let raw ← P384.rawSmul privNat (P384.toRaw pt)
        some (natToFixedBytesBE 48 raw.x).toList
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      if res == "valid" then
        if computed == some sharedBs then
          rep := { rep with validPass := rep.validPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P384.lean",
            leanDecl := "Cslib.Crypto.P384.decodeSEC1 / rawSmul",
            inputSummary := s!"pubLen={pubBs.length} privHex={jStr tv "private"}",
            expected := toHex sharedBs,
            actual := match computed with | none => "none" | some b => toHex b
          } }
      else if res == "invalid" then
        if computed.isNone then
          rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P384.lean",
            leanDecl := "Cslib.Crypto.P384.decodeSEC1",
            inputSummary := s!"pub={toHex pubBs}",
            expected := "none",
            actual := match computed with | none => "none" | some b => s!"some({toHex b})"
          } }
      else
        if computed == some sharedBs then
          rep := { rep with acceptablePass := rep.acceptablePass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := rep.suite, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Primitives/Curves/P384.lean",
            leanDecl := "Cslib.Crypto.P384.decodeSEC1 / rawSmul",
            inputSummary := s!"pub={toHex pubBs}",
            expected := toHex sharedBs,
            actual := match computed with | none => "none" | some b => toHex b
          } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 11. AES-128 & AES-256 CBC (`aes_cbc_pkcs5_test.json`) + Canright S-box -/
def pkcs5Pad (bs : List Byte) : List Byte :=
  let padLen := 16 - (bs.length % 16)
  bs ++ List.replicate padLen ⟨padLen % 256, Nat.mod_lt _ (by decide)⟩

def pkcs5Unpad (bs : List Byte) : Option (List Byte) :=
  if bs.isEmpty || bs.length % 16 != 0 then none
  else
    let p := (bs.getLastD 0).val
    if p == 0 || p > 16 || p > bs.length then none
    else
      let suffix := bs.drop (bs.length - p)
      if suffix.all (fun b => b.val == p) then
        some (bs.take (bs.length - p))
      else none

def aesCbcEncrypt (encBlk : FixedBytes 16 → FixedBytes 16)
    (iv : List Byte) (padded : List Byte) : List Byte :=
  let rec go (fuel : Nat) (prev : List Byte) (rem : List Byte) (acc : List Byte) : List Byte :=
    match fuel, rem with
    | 0, _ | _, [] => acc
    | fuel + 1, _ :: _ =>
      let blk := rem.take 16
      let xored := xorBytes prev blk
      let ctBlk := (encBlk (arrToFB xored.toArray)).toList
      go fuel ctBlk (rem.drop 16) (acc ++ ctBlk)
  go padded.length iv padded []

def aesCbcDecrypt (decBlk : FixedBytes 16 → FixedBytes 16)
    (iv : List Byte) (ct : List Byte) : List Byte :=
  let rec go (fuel : Nat) (prev : List Byte) (rem : List Byte) (acc : List Byte) : List Byte :=
    match fuel, rem with
    | 0, _ | _, [] => acc
    | fuel + 1, _ :: _ =>
      let blk := rem.take 16
      let dec := (decBlk (arrToFB blk.toArray)).toList
      let ptBlk := xorBytes prev dec
      go fuel blk (rem.drop 16) (acc ++ ptBlk)
  go ct.length iv ct []

def runAesCbc (vdir : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile s!"{vdir}/aes_cbc_pkcs5_test.json"
  let mut rep : SuiteReport := {
    primitive := "AES-128/256 (CBC + S-box)"
    suite := "aes_cbc_pkcs5_test.json"
    notes :=
      "Tests AES-128 and AES-256 block cipher + Canright S-box (256 bytes); " ++
      "AES-192 group (72 vectors) skipped as unimplemented"
  }
  -- Check all 256 Canright S-box / invSbox values against AES.sbox / AES.invSbox
  for b in [:256] do
    if AES.Canright.sbox b != AES.sbox b || AES.Canright.invSbox (AES.sbox b) != b then
      rep := { rep with failures := rep.failures.push {
        suite := rep.suite, tcId := 10000 + b, result := "valid", flags := ["CanrightSBox"],
        comment := "Canright S-box mismatch",
        leanFile := "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Canright.lean",
        leanDecl := "Cslib.Crypto.AES.Canright.sbox",
        inputSummary := s!"b={b}",
        expected := s!"sbox={AES.sbox b}",
        actual := s!"canright={AES.Canright.sbox b}"
      } }
  for g in jArr j "testGroups" do
    let keyBits := jNat g "keySize"
    if keyBits != 128 && keyBits != 256 then
      rep := { rep with skipped := rep.skipped + (jArr g "tests").size }
    else
      for tv in jArr g "tests" do
        let tcId := jNat tv "tcId"
        let res := jStr tv "result"
        let flags := jStrArr tv "flags"
        let comment := jStr tv "comment"
        let keyArr := (parseHex (jStr tv "key")).toArray
        let ivBs := parseHex (jStr tv "iv")
        let msgBs := parseHex (jStr tv "msg")
        let ctBs := parseHex (jStr tv "ct")
        let encBlk : FixedBytes 16 → FixedBytes 16 :=
          if keyBits == 128 then AES.aes128Encrypt (arrToFB keyArr)
          else AES.aes256Encrypt (arrToFB keyArr)
        let decBlk : FixedBytes 16 → FixedBytes 16 :=
          if keyBits == 128 then AES.aes128Decrypt (arrToFB keyArr)
          else AES.aes256Decrypt (arrToFB keyArr)
        rep := { rep with vectorsRun := rep.vectorsRun + 1 }
        if res == "valid" then
          let enc := aesCbcEncrypt encBlk ivBs (pkcs5Pad msgBs)
          let dec := pkcs5Unpad (aesCbcDecrypt decBlk ivBs ctBs)
          if enc == ctBs && dec == some msgBs then
            rep := { rep with validPass := rep.validPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Cipher.lean",
              leanDecl :=
                if keyBits == 128 then "Cslib.Crypto.AES.aes128Encrypt"
                else "Cslib.Crypto.AES.aes256Encrypt",
              inputSummary := s!"keyBits={keyBits} msgLen={msgBs.length}",
              expected := toHex ctBs, actual := toHex enc
            } }
        else
          let dec :=
            if ctBs.length % 16 != 0 then none
            else pkcs5Unpad (aesCbcDecrypt decBlk ivBs ctBs)
          if dec.isNone then
            rep := { rep with invalidPass := rep.invalidPass + 1 }
          else
            rep := { rep with failures := rep.failures.push {
              suite := rep.suite, tcId, result := res, flags, comment,
              leanFile := "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Cipher.lean",
              leanDecl :=
                if keyBits == 128 then "Cslib.Crypto.AES.aes128Decrypt"
                else "Cslib.Crypto.AES.aes256Decrypt",
              inputSummary := s!"keyBits={keyBits} ctLen={ctBs.length}",
              expected := "invalid_padding", actual := "accepted"
            } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

/-! ### 12. C2SP Chunked Encryption (Cobblestone KDF + Nonce) -/
def asciiBytesLocal (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

def runCobblestone (extractedPath suiteName : String) : IO SuiteReport := do
  let t0 ← IO.monoMsNow
  let j ← readJsonFile extractedPath
  let arr := match j with | .arr a => a | _ => #[]
  let mut rep : SuiteReport := {
    primitive := "C2SP Cobblestone (HKDF+Nonce)"
    suite := suiteName
    notes :=
      "Verifies cobblestoneHKDFInfo + HKDF.hkdfExpandSHA512 key/nonce derivation " ++
      "and cobblestoneNonce rollover on extracted salts"
  }
  for tv in arr do
    let tcId := jNat tv "tcId"
    let aead := jStr tv "aead"
    let res := jStr tv "result"
    let flags := jStrArr tv "flags"
    let comment := jStr tv "comment"
    let keyBs := parseHex (jStr tv "key")
    let ctxBs := parseHex (jStr tv "ctx")
    let saltBs := parseHex (jStr tv "salt")
    let expAk := parseHex (jStr tv "aeadKey")
    let expBn := parseHex (jStr tv "baseNonce")
    if expAk.isEmpty || saltBs.length != 24 then
      rep := { rep with skipped := rep.skipped + 1 }
    else
      let info := Protocols.AEAD.cobblestoneHKDFInfo (asciiBytesLocal aead) saltBs ctxBs
      let outLen := expAk.length + expBn.length
      let derived := HKDF.hkdfExpandSHA512 keyBs info outLen
      rep := { rep with vectorsRun := rep.vectorsRun + 1 }
      match derived with
      | some okm =>
        let gotAk := okm.take expAk.length
        let gotBn := okm.drop expAk.length
        -- Also exercise cobblestoneNonce at chunk 0 and chunk 256 (0x100 rollover)
        let bnFB : FixedBytes 12 := arrToFB gotBn.toArray
        let n0 := (Protocols.AEAD.cobblestoneNonce bnFB 0).toList
        let n256 := (Protocols.AEAD.cobblestoneNonce bnFB 256).toList
        let nonceOk := n0 == gotBn && n256 != gotBn
        if gotAk == expAk && gotBn == expBn && nonceOk then
          if res == "valid" then rep := { rep with validPass := rep.validPass + 1 }
          else rep := { rep with invalidPass := rep.invalidPass + 1 }
        else
          rep := { rep with failures := rep.failures.push {
            suite := suiteName, tcId, result := res, flags, comment,
            leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Chunked/C2SP.lean",
            leanDecl := "Cslib.Crypto.Protocols.AEAD.cobblestoneHKDFInfo",
            inputSummary := s!"aead={aead} ctxLen={ctxBs.length} saltLen={saltBs.length}",
            expected := s!"aeadKey={toHex expAk} baseNonce={toHex expBn}",
            actual := s!"aeadKey={toHex gotAk} baseNonce={toHex gotBn} nonceOk={nonceOk}"
          } }
      | none =>
        rep := { rep with failures := rep.failures.push {
          suite := suiteName, tcId, result := res, flags, comment,
          leanFile := "CslibFrontier/Crypto/Protocols/AEAD/Chunked/C2SP.lean",
          leanDecl := "Cslib.Crypto.Protocols.AEAD.cobblestoneHKDFInfo",
          inputSummary := s!"aead={aead}",
          expected := s!"aeadKey={toHex expAk}", actual := "none"
        } }
  let t1 ← IO.monoMsNow
  pure { rep with elapsedMs := t1 - t0 }

end WycheproofHarness

def main (args : List String) : IO Unit := do
  let vdir := args.head?.getD "wycheproof/testvectors_v1"
  let outPath := (args.drop 1).head?.getD "wycheproof_results.json"
  let filter := (args.drop 2).head?.getD "all"
  let cobbleDir := (args.drop 3).head?.getD "."
  let runOne (name : String) (act : IO WycheproofHarness.SuiteReport)
      (acc : Array WycheproofHarness.SuiteReport) : IO (Array WycheproofHarness.SuiteReport) := do
    if filter == "all" || filter == name then
      IO.println s!"[RUN] {name}..."
      let r ← act
      IO.println (
        s!"[DONE] {r.suite}: run={r.vectorsRun} valid={r.validPass} " ++
        s!"invalid={r.invalidPass} acc={r.acceptablePass} skip={r.skipped} " ++
        s!"fail={r.failures.size} ({r.elapsedMs} ms)")
      if r.notes != "" then IO.println s!"       notes: {r.notes}"
      for f in r.failures do
        IO.println (
          s!"  [FAIL] tcId={f.tcId} ({f.result}) flags={f.flags} " ++
          s!"comment={f.comment} | exp={f.expected} | act={f.actual}")
      pure (acc.push r)
    else
      pure acc

  let mut reps : Array WycheproofHarness.SuiteReport := #[]
  reps ← runOne "chacha20_poly1305" (WycheproofHarness.runChaCha20Poly1305 vdir) reps
  reps ← runOne "chacha20_counter" (WycheproofHarness.runChaCha20Counter vdir) reps
  reps ← runOne "aes_gcm_siv" (WycheproofHarness.runAesGcmSiv vdir) reps
  reps ← runOne "aes_cbc" (WycheproofHarness.runAesCbc vdir) reps
  reps ← runOne "hmac_sha256"
    (WycheproofHarness.runHmac vdir "hmac_sha256_test.json" "HMAC-SHA256"
      "Cslib.Crypto.HMAC.hmacSHA256Bytes" HMAC.hmacSHA256Bytes) reps
  reps ← runOne "hmac_sha512"
    (WycheproofHarness.runHmac vdir "hmac_sha512_test.json" "HMAC-SHA512"
      "Cslib.Crypto.HMAC.hmacSHA512Bytes" HMAC.hmacSHA512Bytes) reps
  reps ← runOne "hkdf_sha256"
    (WycheproofHarness.runHkdf vdir "hkdf_sha256_test.json" "HKDF-SHA256"
      "Cslib.Crypto.HKDF.hkdfSHA256" HKDF.hkdfSHA256) reps
  reps ← runOne "hkdf_sha512"
    (WycheproofHarness.runHkdf vdir "hkdf_sha512_test.json" "HKDF-SHA512"
      "Cslib.Crypto.HKDF.hkdfSHA512" HKDF.hkdfSHA512) reps
  reps ← runOne "pbkdf2_hmacsha256" (WycheproofHarness.runPbkdf2Sha256 vdir) reps
  reps ← runOne "ed25519" (WycheproofHarness.runEd25519 vdir) reps
  reps ← runOne "x25519" (WycheproofHarness.runX25519 vdir) reps
  reps ← runOne "ecdh_p256" (WycheproofHarness.runEcdhP256 vdir) reps
  reps ← runOne "ecdh_p384" (WycheproofHarness.runEcdhP384 vdir) reps
  let cob128 := "c2sp_chunked_encryption_aes_128_gcm_test.json"
  let cob256 := "c2sp_chunked_encryption_aes_256_gcm_test.json"
  reps ← runOne "cobblestone128"
    (WycheproofHarness.runCobblestone s!"{cobbleDir}/{cob128}.extracted.json" cob128) reps
  reps ← runOne "cobblestone256"
    (WycheproofHarness.runCobblestone s!"{cobbleDir}/{cob256}.extracted.json" cob256) reps

  let outJson := Json.arr (reps.map WycheproofHarness.SuiteReport.toJson)
  IO.FS.writeFile outPath (outJson.pretty ++ "\n")
  IO.println s!"Wrote {reps.size} suite reports to {outPath}"
