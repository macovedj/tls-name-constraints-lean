import Constraints

open Constraints

private def hexVal (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

private def decodeHexChars : List Char → Option (List UInt8)
  | [] => some []
  | c1 :: c2 :: rest => do
    let hi ← hexVal c1
    let lo ← hexVal c2
    let tail ← decodeHexChars rest
    some ((hi * 16 + lo) :: tail)
  | _ => none

private def decodeBytes (token : String) : Option (List UInt8) :=
  if token == "-" then some []
  else decodeHexChars token.toList

private def parseReach : String → Option Reach
  | "names" => some .names
  | "webpki" => some .webpki
  | _ => none

private def formatBool (b : Bool) : String :=
  if b then "1" else "0"

private def formatVerdict : Except VerifyCode Unit → String
  | .ok () => "ok"
  | .error .subtreeMinmax => "minmax"
  | .error .permittedViolation => "permitted"
  | .error .excludedViolation => "excluded"
  | .error .unsupportedConstraintSyntax => "syntax"
  | .error .unsupportedNameSyntax => "name_syntax"

private def handleLine (line : String) : Except String String :=
  match line.splitOn " " with
  | ["dns_within", dnsHex, baseHex] =>
    match decodeBytes dnsHex, decodeBytes baseHex with
    | some dns, some base => .ok (formatBool (dnsWithin dns base))
    | _, _ => .error s!"bad hex in dns_within: {line}"
  | ["wildcard_reaches", reachStr, dnsHex, baseHex] =>
    match parseReach reachStr, decodeBytes dnsHex, decodeBytes baseHex with
    | some reach, some dns, some base => .ok (formatBool (wildcardReaches dns base reach))
    | _, _, _ => .error s!"bad args in wildcard_reaches: {line}"
  | ["host_like", nameHex] =>
    match decodeBytes nameHex with
    | some name => .ok (formatBool (hostLike name))
    | none => .error s!"bad hex in host_like: {line}"
  | ["name_within", reachStr, dnsHex, derHex] =>
    match parseReach reachStr, decodeBytes dnsHex, decodeBytes derHex with
    | some reach, some dns, some der => .ok (formatVerdict (nameWithinDns dns der reach))
    | _, _, _ => .error s!"bad args in name_within: {line}"
  | _ => .error s!"unknown command: {line}"

private def stripLineEnd (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse)

partial def loop (stdin stdout : IO.FS.Stream) : IO UInt32 := do
  let raw ← stdin.getLine
  if raw.isEmpty then
    return 0
  let line := stripLineEnd raw
  if line.isEmpty then
    loop stdin stdout
  else
    match handleLine line with
    | .ok out =>
      stdout.putStrLn out
      loop stdin stdout
    | .error err =>
      IO.eprintln err
      return 1

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let code ← loop stdin stdout
  stdout.flush
  return code
