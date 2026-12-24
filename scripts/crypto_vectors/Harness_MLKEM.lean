import Lean.Data.Json
import CslibFrontier.Crypto.Protocols.KEM.MLKEM.ByteEncoding

open Cslib.Crypto Cslib.Crypto.MLKEM Lean

namespace MLKEMHarness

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

def runSuite (vdir fn prim : String) (P : Params) (hStd : P.IsStandard) : IO Json := do
  let t0 ← IO.monoMsNow
  let raw ← IO.FS.readFile s!"{vdir}/{fn}"
  let j ← match Json.parse raw with
    | .ok x => pure x
    | .error e => throw <| IO.userError e
  let mut runCnt : Nat := 0
  let mut validPass : Nat := 0
  let mut invalidPass : Nat := 0
  let mut fails : Array Json := #[]
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let ekBs := parseHex (jStr tv "ek")
      let cBs := parseHex (jStr tv "c")
      let ekOk := checkEncapsKeyBytes hStd ekBs
      runCnt := runCnt + 1
      if res == "valid" then
        let cOk := (decodeCiphertextBytes hStd cBs).isSome
        if ekOk && cOk then
          validPass := validPass + 1
        else
          let recJ := Json.mkObj [
            ("suite", .str fn), ("tcId", .num tcId), ("result", .str res),
            ("flags", Json.arr (flags.map Json.str).toArray),
            ("lean_file", .str "CslibFrontier/Crypto/Protocols/KEM/MLKEM/ByteEncoding.lean"),
            ("lean_decl", .str "Cslib.Crypto.MLKEM.checkEncapsKeyBytes"),
            ("expected", .str "ekOk=true cOk=true"),
            ("actual", .str s!"ekOk={ekOk} cOk={cOk}")
          ]
          IO.println s!"  [FAIL] {fn} tcId={tcId} ({res}) ekOk={ekOk} cOk={cOk}"
          fails := fails.push recJ
      else
        -- invalid (ModulusOverflow or bad length): checkEncapsKeyBytes must return false
        if !ekOk then
          invalidPass := invalidPass + 1
        else
          let recJ := Json.mkObj [
            ("suite", .str fn), ("tcId", .num tcId), ("result", .str res),
            ("flags", Json.arr (flags.map Json.str).toArray),
            ("lean_file", .str "CslibFrontier/Crypto/Protocols/KEM/MLKEM/ByteEncoding.lean"),
            ("lean_decl", .str "Cslib.Crypto.MLKEM.checkEncapsKeyBytes"),
            ("expected", .str "false (ModulusOverflow)"),
            ("actual", .str "true")
          ]
          IO.println s!"  [FAIL] {fn} tcId={tcId} ({res}) flags={flags} accepted!"
          fails := fails.push recJ
  let t1 ← IO.monoMsNow
  IO.println (
    s!"[MLKEM] {fn}: run={runCnt} valid={validPass} invalid={invalidPass} " ++
    s!"fail={fails.size} ({t1 - t0} ms)")
  pure <| Json.mkObj [
    ("primitive", .str prim),
    ("suite", .str fn),
    ("vectors_run", .num runCnt),
    ("valid_pass", .num validPass),
    ("invalid_pass", .num invalidPass),
    ("acceptable_pass", .num 0),
    ("skipped", .num 0),
    ("failure_count", .num fails.size),
    ("elapsed_ms", .num (t1 - t0)),
    ("notes", .str (
      "Verifies FIPS 203 Section 7.2 checkEncapsKeyBytes " ++
      "(type + 12-bit < 3329 modulus check) and Section 7.3 decodeCiphertextBytes")),
    ("failures", Json.arr fails)
  ]

end MLKEMHarness

def main (args : List String) : IO Unit := do
  let vdir := args.head?.getD "wycheproof/testvectors_v1"
  let outPath := (args.drop 1).head?.getD "mlkem_results.json"
  let mut reps : Array Json := #[]
  reps := reps.push <| ← MLKEMHarness.runSuite vdir
    "mlkem_512_encaps_test.json" "ML-KEM-512 (FIPS 203 §7.2/7.3)" mlkem512 (Or.inl rfl)
  reps := reps.push <| ← MLKEMHarness.runSuite vdir
    "mlkem_768_encaps_test.json" "ML-KEM-768 (FIPS 203 §7.2/7.3)" mlkem768 mlkem768_isStandard
  reps := reps.push <| ← MLKEMHarness.runSuite vdir
    "mlkem_1024_encaps_test.json" "ML-KEM-1024 (FIPS 203 §7.2/7.3)" mlkem1024 mlkem1024_isStandard
  IO.FS.writeFile outPath ((Json.arr reps).pretty ++ "\n")
  IO.println s!"Wrote {reps.size} ML-KEM reports to {outPath}"
