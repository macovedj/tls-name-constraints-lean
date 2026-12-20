namespace Constraints

/-- ASCII byte constants matching `constraints.rs`. -/
def dotByte : UInt8 := 46         -- b'.'
def starByte : UInt8 := 42        -- b'*'
def hyphenByte : UInt8 := 45      -- b'-'
def underscoreByte : UInt8 := 95  -- b'_'

/-- ASCII case folding matching Rust's `u8::to_ascii_lowercase`. -/
def asciiToLower (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- Byte-slice ASCII case-insensitive equality matching `slice::eq_ignore_ascii_case`. -/
def eqIgnoreAsciiCase : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => asciiToLower a == asciiToLower b && eqIgnoreAsciiCase as bs
  | _, _ => false

/-- ASCII alphanumeric predicate matching `u8::is_ascii_alphanumeric`. -/
def isAsciiAlphanumeric (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- Mirror of `Reach` (`constraints.rs` L142-152). -/
inductive Reach where
  | names
  | webpki
  deriving Repr, DecidableEq, BEq

/-- Mirror of the `VerifyCode` variants returned by `constraints.rs`. -/
inductive VerifyCode where
  | unsupportedConstraintSyntax
  | unsupportedNameSyntax
  | subtreeMinmax
  | permittedViolation
  | excludedViolation
  deriving Repr, DecidableEq, BEq

/-- Mirror of `dns_within` (`constraints.rs` L77-89). -/
def dnsWithin (dns base : List UInt8) : Bool :=
  match base with
  | [] => true
  | b0 :: _ =>
    if dns.length < base.length then
      false
    else
      let offset := dns.length - base.length
      let tail := dns.drop offset
      if dns.length > base.length && b0 != dotByte && dns.getD (offset - 1) 0 != dotByte then
        false
      else
        eqIgnoreAsciiCase tail base

/-- Mirror of `dns.strip_prefix(b"*.")`. -/
def stripWildcardPrefix : List UInt8 → Option (List UInt8)
  | b1 :: b2 :: rest => if b1 == starByte && b2 == dotByte then some rest else none
  | _ => none

/-- Mirror of `slice.iter().position(p)`. -/
def firstPos {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if p x then some 0 else (firstPos p xs).map (· + 1)

/-- Mirror of `wildcard_reaches` for `Name::Dns(dns)` (`constraints.rs` L193-209). -/
def wildcardReaches (dns base : List UInt8) (reach : Reach) : Bool :=
  match stripWildcardPrefix dns with
  | none => false
  | some parent =>
    if reach == Reach.names && base.head? == some dotByte then
      false
    else if base.length < dns.length then
      false
    else
      match firstPos (· == dotByte) (base.drop 1) with
      | none => false
      | some dot => eqIgnoreAsciiCase (base.drop (dot + 2)) parent

/-- Loop body mirroring `host_like` (`constraints.rs` L260-281). -/
def hostLikeAux (name : List UInt8) (last : Nat) (idx : Nat) : Bool :=
  if h : idx < name.length then
    let byte := name[idx]
    if isAsciiAlphanumeric byte || byte == underscoreByte then
      hostLikeAux name last (idx + 1)
    else
      let inside := decide (idx > 0 && idx < last)
      if inside && byte == hyphenByte then
        hostLikeAux name last (idx + 1)
      else if inside
              && byte == dotByte
              && name.getD (idx + 1) 0 != dotByte
              && name.getD (idx + 1) 0 != hyphenByte
              && name.getD (idx - 1) 0 != hyphenByte then
        hostLikeAux name last (idx + 1)
      else
        false
  else
    true
termination_by name.length - idx

/-- Mirror of `host_like` (`constraints.rs` L260-281). -/
def hostLike (name : List UInt8) : Bool :=
  !name.isEmpty && hostLikeAux name (name.length - 1) 0

/-- Big-endian length accumulator for DER long-form lengths (`constraints.rs` L38-40). -/
def decodeBigEndian : List UInt8 → Nat → Nat
  | [], acc => acc
  | b :: bs, acc => decodeBigEndian bs (acc * 256 + b.toNat)

/-- Mirror of `element` (`constraints.rs` L27-44). -/
def element (input : List UInt8) : Option (UInt8 × List UInt8 × List UInt8) :=
  match input with
  | tag :: first :: rest =>
    if first < 0x80 then
      let len := first.toNat
      if rest.length < len then
        none
      else
        some (tag, rest.take len, rest.drop len)
    else
      let count := (first &&& 0x7f).toNat
      if count == 0 || count > 4 || rest.length < count then
        none
      else
        let lenBytes := rest.take count
        let rest' := rest.drop count
        let len := decodeBigEndian lenBytes 0
        if rest'.length < len then
          none
        else
          some (tag, rest'.take len, rest'.drop len)
  | _ => none

theorem element_rest_lt {input : List UInt8} {tag : UInt8} {val rest : List UInt8}
    (h : element input = some (tag, val, rest)) : rest.length < input.length := by
  cases input with
  | nil => simp [element] at h
  | cons t xs =>
    cases xs with
    | nil => simp [element] at h
    | cons f rs =>
      simp only [element] at h
      split at h
      · split at h
        · contradiction
        · injection h with hEq
          cases hEq
          simp only [List.length_drop, List.length_cons]
          omega
      · split at h
        · contradiction
        · split at h
          · contradiction
          · injection h with hEq
            cases hEq
            simp only [List.length_drop, List.length_cons]
            omega

/-- Mirror of `elements` (`constraints.rs` L47-55). -/
def elements (input : List UInt8) : Option (List (UInt8 × List UInt8)) :=
  if input.isEmpty then
    some []
  else
    match h : element input with
    | none => none
    | some (tag, value, rest) =>
      have : rest.length < input.length := element_rest_lt h
      match elements rest with
      | none => none
      | some more => some ((tag, value) :: more)
termination_by input.length

/-- Mirror of `plain_subtree` (`constraints.rs` L111-114). -/
def plainSubtree (rest : List (UInt8 × List UInt8)) : Bool :=
  rest.all fun (tag, value) => tag == 0x80 && value.all (· == 0)

/-- Parse one `GeneralSubtrees` list for `subtrees` (`constraints.rs` L127-135). -/
def parseSubtreeEntries (kind : UInt8) : List (UInt8 × List UInt8) → Except VerifyCode (List (List UInt8 × Bool))
  | [] => .ok []
  | (seqTag, subtree) :: rest =>
    if seqTag != 0x30 then
      .error .unsupportedConstraintSyntax
    else
      match elements subtree with
      | none => .error .unsupportedConstraintSyntax
      | some [] => .error .unsupportedConstraintSyntax
      | some ((baseKind, base) :: tail) => do
        let more ← parseSubtreeEntries kind rest
        if baseKind == kind then
          .ok ((base, plainSubtree tail) :: more)
        else
          .ok more

/-- Mirror of `subtrees` (`constraints.rs` L119-138). -/
def subtrees (parts : List (UInt8 × List UInt8)) (tag kind : UInt8) :
    Except VerifyCode (List (List UInt8 × Bool)) :=
  match parts with
  | [] => .ok []
  | (part, list) :: rest =>
    if part != tag then
      subtrees rest tag kind
    else
      match elements list with
      | none => .error .unsupportedConstraintSyntax
      | some seqs => do
        let here ← parseSubtreeEntries kind seqs
        let more ← subtrees rest tag kind
        .ok (here ++ more)

/-- Permitted loop of `name_within` for `Name::Dns` (`constraints.rs` L164-170). -/
def checkPermitted (dns : List UInt8) : List (List UInt8 × Bool) → Bool → Except VerifyCode Bool
  | [], matched => .ok matched
  | (base, plain) :: rest, matched =>
    if !plain then
      .error .subtreeMinmax
    else
      checkPermitted dns rest (matched || dnsWithin dns base)

/-- Excluded loop of `name_within` for `Name::Dns` (`constraints.rs` L174-181). -/
def checkExcluded (dns : List UInt8) (reach : Reach) : List (List UInt8 × Bool) → Except VerifyCode Unit
  | [] => .ok ()
  | (base, plain) :: rest =>
    if !plain then
      .error .subtreeMinmax
    else if dnsWithin dns base || wildcardReaches dns base reach then
      .error .excludedViolation
    else
      checkExcluded dns reach rest

/-- Parsed-subtree core of `name_within` for `Name::Dns` (`constraints.rs` L164-182). -/
def nameWithinDnsSubtrees (dns : List UInt8) (permitted excluded : List (List UInt8 × Bool))
    (reach : Reach) : Except VerifyCode Unit := do
  let matched ← checkPermitted dns permitted permitted.isEmpty
  if !matched then
    .error .permittedViolation
  else
    checkExcluded dns reach excluded

/-- Full DER mirror of `name_within` for `Name::Dns` (`constraints.rs` L157-183). -/
def nameWithinDns (dns constraints : List UInt8) (reach : Reach) : Except VerifyCode Unit := do
  let parts ← match elements constraints with
    | some p => .ok p
    | none => .error .unsupportedConstraintSyntax
  let permitted ← subtrees parts 0xa0 0x82
  let matched ← checkPermitted dns permitted permitted.isEmpty
  if !matched then
    .error .permittedViolation
  else
    let excluded ← subtrees parts 0xa1 0x82
    checkExcluded dns reach excluded

/-- Path-level DNS check across a list of parsed `(permitted, excluded)` constraint pairs,
    mirroring the path loop in `leaf_common_names` (`constraints.rs` L293-305). -/
def pathWithinDnsSubtrees (dns : List UInt8)
    (path : List (List (List UInt8 × Bool) × List (List UInt8 × Bool)))
    (reach : Reach) : Except VerifyCode Unit :=
  match path with
  | [] => .ok ()
  | (permitted, excluded) :: rest => do
    nameWithinDnsSubtrees dns permitted excluded reach
    pathWithinDnsSubtrees dns rest reach

end Constraints
