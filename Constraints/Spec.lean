import Constraints.Mirror

namespace Constraints

/-- ASCII-lowercased byte list. -/
def lowerBytes (bs : List UInt8) : List UInt8 :=
  bs.map asciiToLower

/-- Semantic ASCII case-insensitive equality. -/
abbrev EqIc (a b : List UInt8) : Prop :=
  lowerBytes a = lowerBytes b

/-- A raw single DNS label: non-empty and containing no dot byte. -/
def RawLabel (l : List UInt8) : Prop :=
  l ≠ [] ∧ dotByte ∉ l

/-- A concrete single DNS label: non-empty, dot-free, and wildcard-free. -/
def ConcreteLabel (l : List UInt8) : Prop :=
  l ≠ [] ∧ dotByte ∉ l ∧ starByte ∉ l

/-- Allowed interior bytes of a `host_like` label (letters, digits, `_`, `-`). -/
def HostLikeByte (b : UInt8) : Prop :=
  isAsciiAlphanumeric b = true ∨ b = underscoreByte ∨ b = hyphenByte

/-- A single label valid under OpenSSL's `cn2dnsid` / `host_like` rules:
    non-empty, bytes in `[A-Za-z0-9_-]`, neither starting nor ending with `-`. -/
def HostLikeLabel (l : List UInt8) : Prop :=
  l ≠ [] ∧
  (∀ b ∈ l, HostLikeByte b) ∧
  l.head? ≠ some hyphenByte ∧
  l.getLast? ≠ some hyphenByte

/-- The wildcard DNS name `*.parent`. -/
def wildcardOf (parent : List UInt8) : List UInt8 :=
  starByte :: dotByte :: parent

/-- Substituting one concrete label `label` for `*` in `*.parent`. -/
def expandWildcard (label parent : List UInt8) : List UInt8 :=
  label ++ dotByte :: parent

/-- Structural suffix specification of `dnsWithin`. -/
def DnsWithinSpec (dns base : List UInt8) : Prop :=
  match base with
  | [] => True
  | b0 :: _ =>
    if b0 = dotByte then
      ∃ p : List UInt8, EqIc dns (p ++ base)
    else
      EqIc dns base ∨ ∃ p : List UInt8, EqIc dns (p ++ dotByte :: base)

/-- Joining a list of labels with `.` bytes. -/
def joinLabels : List (List UInt8) → List UInt8
  | [] => []
  | [l] => l
  | l :: ls => l ++ dotByte :: joinLabels ls

/-- Structural specification of `host_like`: one or more valid `HostLikeLabel`s joined by `.`. -/
def HostLikeSpec (name : List UInt8) : Prop :=
  ∃ ls : List (List UInt8), ls.length ≥ 1 ∧ (∀ l ∈ ls, HostLikeLabel l) ∧ name = joinLabels ls

/-- Every subtree in a parsed list has plain min/max (`plain = true`). -/
def AllPlain (xs : List (List UInt8 × Bool)) : Prop :=
  ∀ x ∈ xs, x.2 = true

/-- Semantic permitted check for one concrete DNS name. -/
def PermittedAllows (dns : List UInt8) (permitted : List (List UInt8 × Bool)) : Prop :=
  permitted = [] ∨ ∃ x ∈ permitted, dnsWithin dns x.1 = true

/-- Semantic excluded check for one concrete DNS name (using plain `dnsWithin`). -/
def ExcludedBlocks (dns : List UInt8) (excluded : List (List UInt8 × Bool)) : Prop :=
  ∃ x ∈ excluded, dnsWithin dns x.1 = true

/-- Semantic acceptability of one concrete DNS name against one certificate's constraints. -/
def SubtreesAllow (dns : List UInt8) (permitted excluded : List (List UInt8 × Bool)) : Prop :=
  PermittedAllows dns permitted ∧ ¬ ExcludedBlocks dns excluded

/-- Semantic acceptability of one concrete DNS name against a whole CA path. -/
def PathAllows (dns : List UInt8)
    (path : List (List (List UInt8 × Bool) × List (List UInt8 × Bool))) : Prop :=
  ∀ c ∈ path, SubtreesAllow dns c.1 c.2

end Constraints
