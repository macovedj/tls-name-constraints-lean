import Constraints.Mirror
import Constraints.Spec

namespace Constraints

/-!
## 1. ASCII case-folding and byte-level foundations
-/

@[simp] theorem reach_beq_names_names : (Reach.names == Reach.names) = true := rfl
@[simp] theorem reach_beq_webpki_names : (Reach.webpki == Reach.names) = false := rfl

theorem asciiToLower_idempotent (b : UInt8) :
    asciiToLower (asciiToLower b) = asciiToLower b := by
  revert b
  decide

@[simp] theorem asciiToLower_dot : asciiToLower dotByte = dotByte := by decide
@[simp] theorem asciiToLower_star : asciiToLower starByte = starByte := by decide

theorem asciiToLower_eq_dot_iff (b : UInt8) :
    asciiToLower b = dotByte ↔ b = dotByte := by
  revert b
  decide

theorem asciiToLower_eq_star_iff (b : UInt8) :
    asciiToLower b = starByte ↔ b = starByte := by
  revert b
  decide

theorem isAsciiAlphanumeric_ne_dot {b : UInt8} (h : isAsciiAlphanumeric b = true) :
    b ≠ dotByte := by
  revert b h; decide

theorem isAsciiAlphanumeric_ne_star {b : UInt8} (h : isAsciiAlphanumeric b = true) :
    b ≠ starByte := by
  revert b h; decide

theorem isAsciiAlphanumeric_ne_hyphen {b : UInt8} (h : isAsciiAlphanumeric b = true) :
    b ≠ hyphenByte := by
  revert b h; decide

theorem hostLikeByte_ne_dot {b : UInt8} (h : HostLikeByte b) : b ≠ dotByte := by
  rcases h with h | h | h
  · exact isAsciiAlphanumeric_ne_dot h
  · subst h; decide
  · subst h; decide

theorem hostLikeByte_ne_star {b : UInt8} (h : HostLikeByte b) : b ≠ starByte := by
  rcases h with h | h | h
  · exact isAsciiAlphanumeric_ne_star h
  · subst h; decide
  · subst h; decide

theorem hostLikeLabel_to_concrete {l : List UInt8} (h : HostLikeLabel l) : ConcreteLabel l := by
  rcases h with ⟨hne, hbytes, _, _⟩
  refine ⟨hne, ?_, ?_⟩
  · intro hdot
    exact hostLikeByte_ne_dot (hbytes dotByte hdot) rfl
  · intro hstar
    exact hostLikeByte_ne_star (hbytes starByte hstar) rfl

theorem concreteLabel_to_raw {l : List UInt8} (h : ConcreteLabel l) : RawLabel l :=
  ⟨h.1, h.2.1⟩

theorem hostLikeLabel_to_raw {l : List UInt8} (h : HostLikeLabel l) : RawLabel l :=
  concreteLabel_to_raw (hostLikeLabel_to_concrete h)

theorem hostLikeLabel_replicate_a {n : Nat} (hn : n ≥ 1) :
    HostLikeLabel (List.replicate n 97) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro b hb
    rw [List.mem_replicate] at hb
    rcases hb with ⟨_, rfl⟩
    left; decide
  · cases n with
    | zero => omega
    | succ k => simp [List.replicate_succ, hyphenByte]
  · cases n with
    | zero => omega
    | succ k => simp [List.getLast?_replicate, hyphenByte]

@[simp] theorem lowerBytes_idempotent (bs : List UInt8) :
    lowerBytes (lowerBytes bs) = lowerBytes bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [lowerBytes, asciiToLower_idempotent]

@[simp] theorem lowerBytes_length (bs : List UInt8) : (lowerBytes bs).length = bs.length := by
  simp [lowerBytes]

@[simp] theorem lowerBytes_append (a b : List UInt8) :
    lowerBytes (a ++ b) = lowerBytes a ++ lowerBytes b := by
  simp [lowerBytes]

@[simp] theorem lowerBytes_drop (n : Nat) (bs : List UInt8) :
    lowerBytes (bs.drop n) = (lowerBytes bs).drop n := by
  simp [lowerBytes, List.map_drop]

theorem eqIgnoreAsciiCase_iff_eqIc (a b : List UInt8) :
    eqIgnoreAsciiCase a b = true ↔ EqIc a b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [eqIgnoreAsciiCase, EqIc, lowerBytes]
  | cons x xs ih =>
    cases b with
    | nil => simp [eqIgnoreAsciiCase, EqIc, lowerBytes]
    | cons y ys =>
      simp [eqIgnoreAsciiCase, EqIc, lowerBytes, ih]

theorem eqIc_refl (a : List UInt8) : EqIc a a := rfl
theorem eqIc_symm {a b : List UInt8} (h : EqIc a b) : EqIc b a := h.symm
theorem eqIc_trans {a b c : List UInt8} (h1 : EqIc a b) (h2 : EqIc b c) : EqIc a c := h1.trans h2

theorem eqIc_length {a b : List UInt8} (h : EqIc a b) : a.length = b.length := by
  have := congrArg List.length h
  simpa [lowerBytes] using this

theorem eqIc_append {a1 a2 b1 b2 : List UInt8} (h1 : EqIc a1 b1) (h2 : EqIc a2 b2) :
    EqIc (a1 ++ a2) (b1 ++ b2) := by
  simp only [EqIc, lowerBytes_append]
  rw [h1, h2]

theorem eqIc_drop {a b : List UInt8} (n : Nat) (h : EqIc a b) :
    EqIc (a.drop n) (b.drop n) := by
  simp only [EqIc, lowerBytes_drop]
  rw [h]

theorem eqIc_getElem {a b : List UInt8} (h : EqIc a b) {i : Nat}
    (ha : i < a.length) (hb : i < b.length) :
    asciiToLower a[i] = asciiToLower b[i] := by
  have h1 : (lowerBytes a)[i]'(by simpa using ha) =
            (lowerBytes b)[i]'(by simpa using hb) := by
    congr 1
  simpa [lowerBytes] using h1

theorem eqIc_head_dot_iff {a b : List UInt8} (h : EqIc a b) :
    a.head? = some dotByte ↔ b.head? = some dotByte := by
  cases a with
  | nil =>
    cases b with
    | nil => simp
    | cons _ _ => simp [EqIc, lowerBytes] at h
  | cons x xs =>
    cases b with
    | nil => simp [EqIc, lowerBytes] at h
    | cons y ys =>
      simp [EqIc, lowerBytes] at h
      rcases h with ⟨hxy, _⟩
      simp only [List.head?_cons, Option.some.injEq]
      constructor
      · intro hx; subst hx
        rw [asciiToLower_dot] at hxy
        exact (asciiToLower_eq_dot_iff y).mp hxy.symm
      · intro hy; subst hy
        rw [asciiToLower_dot] at hxy
        exact (asciiToLower_eq_dot_iff x).mp hxy

theorem getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, hi]

theorem drop_append_add {α : Type} (l suf : List α) (k : Nat) :
    (l ++ suf).drop (l.length + k) = suf.drop k := by
  rw [List.drop_append]
  have h1 : l.drop (l.length + k) = [] := List.drop_eq_nil_of_le (Nat.le_add_right _ _)
  have h2 : l.length + k - l.length = k := Nat.add_sub_cancel_left _ _
  simp [h1, h2]

/-!
## 2. Structural characterization, case-invariance, and transitivity of `dnsWithin`
-/

theorem dnsWithin_iff_spec (dns base : List UInt8) :
    dnsWithin dns base = true ↔ DnsWithinSpec dns base := by
  cases base with
  | nil => simp [dnsWithin, DnsWithinSpec]
  | cons b0 bs =>
    simp only [dnsWithin, DnsWithinSpec]
    by_cases hb0 : b0 = dotByte
    · subst hb0
      simp only [bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        split at h
        · contradiction
        · rename_i hge
          have heq := (eqIgnoreAsciiCase_iff_eqIc _ _).mp h
          refine ⟨dns.take (dns.length - (dotByte :: bs).length), ?_⟩
          have hsplit : dns = dns.take (dns.length - (dotByte :: bs).length) ++
                              dns.drop (dns.length - (dotByte :: bs).length) :=
            (List.take_append_drop _ _).symm
          exact Eq.trans (congrArg lowerBytes hsplit) (eqIc_append (eqIc_refl _) heq)
      · rintro ⟨p, hp⟩
        have hlen := eqIc_length hp
        simp only [List.length_append] at hlen
        have hnotlt : ¬ dns.length < (dotByte :: bs).length := by omega
        simp only [hnotlt, ↓reduceIte]
        rw [eqIgnoreAsciiCase_iff_eqIc]
        have hdrop := eqIc_drop p.length hp
        rw [List.drop_left] at hdrop
        have hoff : dns.length - (dotByte :: bs).length = p.length := by omega
        rwa [hoff]
    · simp only [hb0, ↓reduceIte]
      have hb0_bne : (b0 != dotByte) = true := by simp [hb0]
      simp only [hb0_bne, Bool.and_true]
      constructor
      · intro h
        split at h
        · contradiction
        · rename_i hge
          have hle : (b0 :: bs).length ≤ dns.length := Nat.not_lt.mp hge
          by_cases hgt : dns.length > (b0 :: bs).length
          · simp only [hgt, decide_true, Bool.true_and] at h
            by_cases hdot : dns.getD (dns.length - (b0 :: bs).length - 1) 0 = dotByte
            · have hdot_bne : (dns.getD (dns.length - (b0 :: bs).length - 1) 0 != dotByte) = false := by
                rw [hdot]; rfl
              rw [hdot_bne] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              have heq := (eqIgnoreAsciiCase_iff_eqIc _ _).mp h
              right
              let k := dns.length - (b0 :: bs).length - 1
              have hk_lt : k < dns.length := by omega
              have hdns_k : dns[k] = dotByte := by
                rw [← getD_eq_getElem dns k 0 hk_lt]
                exact hdot
              have hsplit : dns = dns.take k ++ dotByte :: dns.drop (k + 1) := by
                have h1 := (List.take_append_drop k dns).symm
                have h2 : dns.drop k = dns[k] :: dns.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
                rw [h2, hdns_k] at h1
                exact h1
              refine ⟨dns.take k, ?_⟩
              have hk1 : k + 1 = dns.length - (b0 :: bs).length := by omega
              rw [hk1] at hsplit
              exact Eq.trans (congrArg lowerBytes hsplit)
                (eqIc_append (eqIc_refl _) (by simpa [EqIc, lowerBytes] using heq))
            · have hdot_bne : (dns.getD (dns.length - (b0 :: bs).length - 1) 0 != dotByte) = true :=
                bne_iff_ne.mpr hdot
              rw [hdot_bne] at h
              simp only [↓reduceIte] at h
              contradiction
          · simp only [hgt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
            left
            have heq := (eqIgnoreAsciiCase_iff_eqIc _ _).mp h
            have hzero : dns.length - (b0 :: bs).length = 0 := by omega
            rw [hzero, List.drop_zero] at heq
            exact heq
      · intro h
        rcases h with heq | ⟨p, hp⟩
        · have hlen := eqIc_length heq
          have hnotlt : ¬ dns.length < (b0 :: bs).length := by omega
          have hnotgt : ¬ dns.length > (b0 :: bs).length := by omega
          simp only [hnotlt, ↓reduceIte, hnotgt, decide_false, Bool.false_and, Bool.false_eq_true]
          rw [eqIgnoreAsciiCase_iff_eqIc]
          have hzero : dns.length - (b0 :: bs).length = 0 := by omega
          rw [hzero, List.drop_zero]
          exact heq
        · have hlen := eqIc_length hp
          have hlen_rhs : (p ++ dotByte :: b0 :: bs).length = p.length + 1 + (b0 :: bs).length := by
            simp; omega
          have hnotlt : ¬ dns.length < (b0 :: bs).length := by omega
          have hgt : dns.length > (b0 :: bs).length := by omega
          simp only [hnotlt, ↓reduceIte, hgt, decide_true, Bool.true_and]
          have hoff : dns.length - (b0 :: bs).length = p.length + 1 := by omega
          have hidx_lt : p.length < dns.length := by omega
          have hidx_lt2 : p.length < (p ++ dotByte :: b0 :: bs).length := by simp
          have hdot_low := eqIc_getElem hp hidx_lt hidx_lt2
          simp only [List.getElem_append_right (Nat.le_refl p.length), Nat.sub_self,
                     List.getElem_cons_zero, asciiToLower_dot] at hdot_low
          have hdot : dns[p.length] = dotByte := (asciiToLower_eq_dot_iff _).mp hdot_low
          have hgetD : dns.getD (dns.length - (b0 :: bs).length - 1) 0 = dotByte := by
            have : dns.length - (b0 :: bs).length - 1 = p.length := by omega
            rw [this, getD_eq_getElem _ _ _ hidx_lt, hdot]
          have hgetD_bne : (dns.getD (dns.length - (b0 :: bs).length - 1) 0 != dotByte) = false := by
            rw [hgetD]; rfl
          rw [hgetD_bne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eqIgnoreAsciiCase_iff_eqIc]
          have hdrop := eqIc_drop (p.length + 1) hp
          rw [hoff]
          have hdrop_r : (p ++ dotByte :: b0 :: bs).drop (p.length + 1) = b0 :: bs := by
            rw [drop_append_add]; rfl
          rw [hdrop_r] at hdrop
          exact hdrop

theorem dnsWithin_lowerBytes (dns base : List UInt8) :
    dnsWithin (lowerBytes dns) (lowerBytes base) = dnsWithin dns base := by
  apply Bool.eq_iff_iff.mpr
  rw [dnsWithin_iff_spec, dnsWithin_iff_spec]
  cases base with
  | nil => simp [DnsWithinSpec, lowerBytes]
  | cons b0 bs =>
    have hmap : lowerBytes (b0 :: bs) = asciiToLower b0 :: lowerBytes bs := rfl
    rw [hmap]
    simp only [DnsWithinSpec]
    have hdot_iff : asciiToLower b0 = dotByte ↔ b0 = dotByte := asciiToLower_eq_dot_iff b0
    by_cases hb0 : b0 = dotByte
    · subst hb0
      simp only [asciiToLower_dot, ↓reduceIte]
      have hcomp : asciiToLower ∘ asciiToLower = asciiToLower := funext asciiToLower_idempotent
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨p, ?_⟩
        simpa [EqIc, lowerBytes, hcomp] using hp
      · rintro ⟨p, hp⟩
        refine ⟨p, ?_⟩
        simpa [EqIc, lowerBytes, hcomp] using hp
    · have hb0' : asciiToLower b0 ≠ dotByte := fun h => hb0 (hdot_iff.mp h)
      simp only [hb0, hb0', ↓reduceIte]
      constructor
      · rintro (h | ⟨p, hp⟩)
        · left
          change lowerBytes (lowerBytes dns) = lowerBytes (asciiToLower b0 :: lowerBytes bs) at h
          rw [← hmap, lowerBytes_idempotent, lowerBytes_idempotent] at h
          exact h
        · right
          refine ⟨p, ?_⟩
          change lowerBytes (lowerBytes dns) = lowerBytes (p ++ dotByte :: asciiToLower b0 :: lowerBytes bs) at hp
          rw [← hmap, lowerBytes_idempotent] at hp
          have hstep : lowerBytes (p ++ dotByte :: lowerBytes (b0 :: bs)) =
                       lowerBytes (p ++ dotByte :: b0 :: bs) := by
            simp [lowerBytes, asciiToLower_idempotent]
          rw [hstep] at hp
          exact hp
      · rintro (h | ⟨p, hp⟩)
        · left
          change lowerBytes (lowerBytes dns) = lowerBytes (asciiToLower b0 :: lowerBytes bs)
          rw [← hmap, lowerBytes_idempotent, lowerBytes_idempotent]
          exact h
        · right
          refine ⟨p, ?_⟩
          change lowerBytes (lowerBytes dns) = lowerBytes (p ++ dotByte :: asciiToLower b0 :: lowerBytes bs)
          rw [← hmap, lowerBytes_idempotent]
          have hstep : lowerBytes (p ++ dotByte :: lowerBytes (b0 :: bs)) =
                       lowerBytes (p ++ dotByte :: b0 :: bs) := by
            simp [lowerBytes, asciiToLower_idempotent]
          rw [hstep]
          exact hp

theorem dnsWithin_trans {dns b1 b2 : List UInt8}
    (h1 : dnsWithin dns b1 = true) (h2 : dnsWithin b1 b2 = true) :
    dnsWithin dns b2 = true := by
  rw [dnsWithin_iff_spec] at h1 h2 ⊢
  cases b2 with
  | nil => trivial
  | cons c0 cs =>
    cases b1 with
    | nil =>
      simp only [DnsWithinSpec] at h2
      split at h2
      · rcases h2 with ⟨p, hp⟩
        have := eqIc_length hp; simp at this
      · rcases h2 with h2 | ⟨p, hp⟩
        · have := eqIc_length h2; simp at this
        · have := eqIc_length hp; simp at this
    | cons d0 ds =>
      simp only [DnsWithinSpec] at h1 h2 ⊢
      by_cases hc : c0 = dotByte
      · subst hc
        simp only [↓reduceIte] at h2 ⊢
        rcases h2 with ⟨p2, hp2⟩
        by_cases hd : d0 = dotByte
        · subst hd
          simp only [↓reduceIte] at h1
          rcases h1 with ⟨p1, hp1⟩
          refine ⟨p1 ++ p2, ?_⟩
          rw [List.append_assoc]
          exact eqIc_trans hp1 (eqIc_append (eqIc_refl p1) hp2)
        · simp only [hd, ↓reduceIte] at h1
          rcases h1 with h1 | ⟨p1, hp1⟩
          · exact ⟨p2, eqIc_trans h1 hp2⟩
          · refine ⟨p1 ++ dotByte :: p2, ?_⟩
            rw [List.append_assoc, List.cons_append]
            exact eqIc_trans hp1 (eqIc_append (eqIc_refl p1) (eqIc_append (eqIc_refl [dotByte]) hp2))
      · simp only [hc, ↓reduceIte] at h2 ⊢
        by_cases hd : d0 = dotByte
        · subst hd
          simp only [↓reduceIte] at h1
          rcases h1 with ⟨p1, hp1⟩
          rcases h2 with h2 | ⟨p2, hp2⟩
          · have hhead := (eqIc_head_dot_iff h2).mp (by simp)
            simp at hhead
            exact absurd hhead hc
          · right
            refine ⟨p1 ++ p2, ?_⟩
            rw [List.append_assoc]
            exact eqIc_trans hp1 (eqIc_append (eqIc_refl p1) hp2)
        · simp only [hd, ↓reduceIte] at h1
          rcases h1 with h1 | ⟨p1, hp1⟩
          · rcases h2 with h2 | ⟨p2, hp2⟩
            · left; exact eqIc_trans h1 h2
            · right; exact ⟨p2, eqIc_trans h1 hp2⟩
          · rcases h2 with h2 | ⟨p2, hp2⟩
            · right
              refine ⟨p1, ?_⟩
              exact eqIc_trans hp1 (eqIc_append (eqIc_refl p1) (eqIc_append (eqIc_refl [dotByte]) h2))
            · right
              refine ⟨p1 ++ dotByte :: p2, ?_⟩
              rw [List.append_assoc, List.cons_append]
              exact eqIc_trans hp1 (eqIc_append (eqIc_refl p1) (eqIc_append (eqIc_refl [dotByte]) hp2))

/-!
## 3. `firstPos` characterization and `wildcardReaches` structural theorems
-/

theorem firstPos_eq_some_iff {α : Type} [BEq α] [LawfulBEq α] (a : α) (xs : List α) (i : Nat) :
    firstPos (· == a) xs = some i ↔
      ∃ pre suf, xs = pre ++ a :: suf ∧ pre.length = i ∧ a ∉ pre := by
  induction xs generalizing i with
  | nil =>
    simp [firstPos]
  | cons x xs ih =>
    simp only [firstPos]
    by_cases hx : x = a
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hi
        subst hi
        exact ⟨[], xs, rfl, rfl, by simp⟩
      · rintro ⟨pre, suf, hxs, hlen, hnotin⟩
        cases pre with
        | nil => omega
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at hxs
          rcases hxs with ⟨rfl, _⟩
          exact absurd (by simp) hnotin
    · have hx_beq : (x == a) = false := beq_false_of_ne hx
      simp only [hx_beq, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        cases hfp : firstPos (· == a) xs with
        | none => simp [hfp] at h
        | some j =>
          simp [hfp] at h
          subst h
          rcases (ih j).mp hfp with ⟨pre, suf, hxs, hlen, hnotin⟩
          refine ⟨x :: pre, suf, by simp [hxs], by simp [hlen], ?_⟩
          simp [hnotin, Ne.symm hx]
      · rintro ⟨pre, suf, hxs, hlen, hnotin⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hxs
          exact absurd hxs.1 hx
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at hxs
          rcases hxs with ⟨rfl, htail⟩
          have hnotin' : a ∉ ps := fun hm => hnotin (List.mem_cons_of_mem _ hm)
          have hfp : firstPos (· == a) xs = some ps.length :=
            (ih ps.length).mpr ⟨ps, suf, htail, rfl, hnotin'⟩
          simp [hfp, ← hlen]

theorem wildcardReaches_names_iff (parent base : List UInt8) :
    wildcardReaches (wildcardOf parent) base .names = true ↔
      ∃ L, RawLabel L ∧ EqIc base (expandWildcard L parent) := by
  dsimp only [wildcardReaches, wildcardOf, stripWildcardPrefix]
  simp only [beq_self_eq_true, Bool.and_self, reach_beq_names_names, Bool.true_and, ↓reduceIte]
  constructor
  · intro h
    by_cases hdot : base.head? = some dotByte
    · simp [hdot] at h
    · have hdot_beq : (base.head? == some dotByte) = false := beq_false_of_ne hdot
      simp only [hdot_beq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : base.length < (starByte :: dotByte :: parent).length
      · simp only [hlt, ↓reduceIte] at h
        contradiction
      · have hnotlt : ¬ base.length < (starByte :: dotByte :: parent).length := hlt
        simp only [hnotlt, ↓reduceIte] at h
        cases hfp : firstPos (· == dotByte) (base.drop 1) with
        | none => rw [hfp] at h; contradiction
        | some dot =>
          rw [hfp] at h
          have heq := (eqIgnoreAsciiCase_iff_eqIc _ _).mp h
          rcases (firstPos_eq_some_iff dotByte (base.drop 1) dot).mp hfp with
            ⟨pre, suf, hdrop1, hprelen, hnotin⟩
          cases base with
          | nil =>
            simp at hlt
          | cons b0 bs =>
            simp only [List.drop_succ_cons, List.drop_zero] at hdrop1
            have hb0 : b0 ≠ dotByte := by simpa using hdot
            refine ⟨b0 :: pre, ?_, ?_⟩
            · refine ⟨by simp, ?_⟩
              simp [hnotin, Ne.symm hb0]
            · have hdrop2 : (b0 :: bs).drop (dot + 2) = suf := by
                rw [hdrop1, ← hprelen]
                have : (b0 :: (pre ++ dotByte :: suf)).drop (pre.length + 2) =
                       (pre ++ dotByte :: suf).drop (pre.length + 1) := rfl
                rw [this, drop_append_add]; rfl
              rw [hdrop2] at heq
              simp only [expandWildcard, List.cons_append]
              rw [hdrop1]
              exact eqIc_append (eqIc_refl (b0 :: pre)) (eqIc_append (eqIc_refl [dotByte]) heq)
  · rintro ⟨L, ⟨hne, hnotin⟩, heq⟩
    cases L with
    | nil => contradiction
    | cons l0 ls =>
      have hl0_ne : l0 ≠ dotByte := fun h => hnotin (by simp [h])
      have hls_notin : dotByte ∉ ls := fun h => hnotin (List.mem_cons_of_mem _ h)
      have hlen_eq := eqIc_length heq
      simp only [expandWildcard, List.cons_append, List.length_cons, List.length_append] at hlen_eq
      cases base with
      | nil => simp at hlen_eq
      | cons b0 bs =>
        have hb0_ne : b0 ≠ dotByte := by
          intro hb0
          have hhead := (eqIc_head_dot_iff heq).mp (by simp [hb0])
          simp only [expandWildcard, List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          exact hl0_ne hhead
        have hb0_beq : ((b0 :: bs).head? == some dotByte) = false :=
          beq_false_of_ne (by simpa using hb0_ne)
        have hnotlt : ¬ (b0 :: bs).length < (starByte :: dotByte :: parent).length := by
          simp at hlen_eq ⊢
          omega
        simp only [hb0_beq, Bool.false_eq_true, hnotlt, ↓reduceIte]
        have htail_eq : EqIc bs (ls ++ dotByte :: parent) := by
          have := eqIc_drop 1 heq
          simpa [expandWildcard] using this
        have hbs_len : bs.length = ls.length + 1 + parent.length := by
          simp only [List.length_cons] at hlen_eq; omega
        have hlt_bs : ls.length < bs.length := by omega
        have hdot_at : bs[ls.length] = dotByte := by
          have h1 := eqIc_getElem htail_eq hlt_bs (by simp)
          simp only [List.getElem_append_right (Nat.le_refl ls.length), Nat.sub_self,
                     List.getElem_cons_zero, asciiToLower_dot] at h1
          exact (asciiToLower_eq_dot_iff _).mp h1
        have hpre_notin : dotByte ∉ bs.take ls.length := by
          intro hmem
          rw [List.mem_iff_getElem] at hmem
          rcases hmem with ⟨j, hj, hval⟩
          have hj_ls : j < ls.length := by
            have := List.length_take_le ls.length bs
            omega
          have hj_bs : j < bs.length := by omega
          have hbj : bs[j] = dotByte := by simpa [List.getElem_take] using hval
          have h1 := eqIc_getElem htail_eq hj_bs (by simp; omega)
          rw [hbj, asciiToLower_dot, List.getElem_append_left hj_ls] at h1
          have hlsj : ls[j] = dotByte := (asciiToLower_eq_dot_iff _).mp h1.symm
          exact hls_notin (hlsj ▸ List.getElem_mem hj_ls)
        have hbs_split : bs = bs.take ls.length ++ dotByte :: bs.drop (ls.length + 1) := by
          have hdrop := List.drop_eq_getElem_cons hlt_bs
          rw [hdot_at] at hdrop
          have htake := (List.take_append_drop ls.length bs).symm
          rwa [hdrop] at htake
        have hfp : firstPos (· == dotByte) ((b0 :: bs).drop 1) = some ls.length := by
          rw [List.drop_succ_cons, List.drop_zero, firstPos_eq_some_iff]
          refine ⟨bs.take ls.length, bs.drop (ls.length + 1), hbs_split, ?_, hpre_notin⟩
          simp [List.length_take]; omega
        rw [hfp]
        rw [eqIgnoreAsciiCase_iff_eqIc]
        have hdrop2 := eqIc_drop (ls.length + 1) htail_eq
        have hdrop_rhs : (ls ++ dotByte :: parent).drop (ls.length + 1) = parent := by
          rw [drop_append_add]; rfl
        rw [hdrop_rhs] at hdrop2
        exact hdrop2

theorem wildcardReaches_webpki_iff (parent base : List UInt8) :
    wildcardReaches (wildcardOf parent) base .webpki = true ↔
      (base.head? ≠ some dotByte ∧ ∃ L, RawLabel L ∧ EqIc base (expandWildcard L parent)) ∨
      (base.head? = some dotByte ∧ ∃ L, dotByte ∉ L ∧ EqIc base (dotByte :: expandWildcard L parent)) := by
  by_cases hdot : base.head? = some dotByte
  · simp only [hdot, ne_eq, not_true_eq_false, false_and, true_and, false_or]
    cases base with
    | nil => simp at hdot
    | cons b0 bs =>
      simp only [List.head?_cons, Option.some.injEq] at hdot
      subst hdot
      dsimp only [wildcardReaches, wildcardOf, stripWildcardPrefix]
      simp only [beq_self_eq_true, Bool.and_self, reach_beq_webpki_names, Bool.false_and,
                 Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        by_cases hlt : (dotByte :: bs).length < (starByte :: dotByte :: parent).length
        · simp only [hlt, ↓reduceIte] at h; contradiction
        · simp only [hlt, ↓reduceIte] at h
          cases hfp : firstPos (· == dotByte) ((dotByte :: bs).drop 1) with
          | none => rw [hfp] at h; contradiction
          | some dot =>
            rw [hfp] at h
            have heq := (eqIgnoreAsciiCase_iff_eqIc _ _).mp h
            rw [List.drop_succ_cons, List.drop_zero] at hfp
            rcases (firstPos_eq_some_iff dotByte bs dot).mp hfp with ⟨pre, suf, hbs, hprelen, hnotin⟩
            refine ⟨pre, hnotin, ?_⟩
            have hdrop2 : (dotByte :: bs).drop (dot + 2) = suf := by
              rw [hbs, ← hprelen]
              have : (dotByte :: (pre ++ dotByte :: suf)).drop (pre.length + 2) =
                     (pre ++ dotByte :: suf).drop (pre.length + 1) := rfl
              rw [this, drop_append_add]; rfl
            rw [hdrop2] at heq
            rw [hbs]
            simp only [expandWildcard]
            exact eqIc_append (eqIc_refl (dotByte :: pre)) (eqIc_append (eqIc_refl [dotByte]) heq)
      · rintro ⟨L, hnotin, heq⟩
        have hlen_eq := eqIc_length heq
        simp only [expandWildcard, List.length_cons, List.length_append] at hlen_eq
        have hnotlt : ¬ (dotByte :: bs).length < (starByte :: dotByte :: parent).length := by
          simp at hlen_eq ⊢
          omega
        simp only [hnotlt, ↓reduceIte]
        have htail_eq : EqIc bs (L ++ dotByte :: parent) := by
          have := eqIc_drop 1 heq
          simpa [expandWildcard] using this
        have hbs_len : bs.length = L.length + 1 + parent.length := by
          simp at hlen_eq; omega
        have hlt_bs : L.length < bs.length := by omega
        have hdot_at : bs[L.length] = dotByte := by
          have h1 := eqIc_getElem htail_eq hlt_bs (by simp)
          simp only [List.getElem_append_right (Nat.le_refl L.length), Nat.sub_self,
                     List.getElem_cons_zero, asciiToLower_dot] at h1
          exact (asciiToLower_eq_dot_iff _).mp h1
        have hpre_notin : dotByte ∉ bs.take L.length := by
          intro hmem
          rw [List.mem_iff_getElem] at hmem
          rcases hmem with ⟨j, hj, hval⟩
          have hj_L : j < L.length := by
            have := List.length_take_le L.length bs
            omega
          have hj_bs : j < bs.length := by omega
          have hbj : bs[j] = dotByte := by simpa [List.getElem_take] using hval
          have h1 := eqIc_getElem htail_eq hj_bs (by simp; omega)
          rw [hbj, asciiToLower_dot, List.getElem_append_left hj_L] at h1
          have hLj : L[j] = dotByte := (asciiToLower_eq_dot_iff _).mp h1.symm
          exact hnotin (hLj ▸ List.getElem_mem hj_L)
        have hbs_split : bs = bs.take L.length ++ dotByte :: bs.drop (L.length + 1) := by
          have hdrop := List.drop_eq_getElem_cons hlt_bs
          rw [hdot_at] at hdrop
          have htake := (List.take_append_drop L.length bs).symm
          rwa [hdrop] at htake
        have hfp : firstPos (· == dotByte) ((dotByte :: bs).drop 1) = some L.length := by
          rw [List.drop_succ_cons, List.drop_zero, firstPos_eq_some_iff]
          refine ⟨bs.take L.length, bs.drop (L.length + 1), hbs_split, ?_, hpre_notin⟩
          simp [List.length_take]; omega
        rw [hfp]
        rw [eqIgnoreAsciiCase_iff_eqIc]
        have hdrop2 := eqIc_drop (L.length + 1) htail_eq
        have hdrop_rhs : (L ++ dotByte :: parent).drop (L.length + 1) = parent := by
          rw [drop_append_add]; rfl
        rw [hdrop_rhs] at hdrop2
        exact hdrop2
  · simp only [hdot, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    have hdot_beq : (base.head? == some dotByte) = false := beq_false_of_ne hdot
    have hsame : wildcardReaches (wildcardOf parent) base .webpki =
                 wildcardReaches (wildcardOf parent) base .names := by
      simp [wildcardReaches, hdot_beq]
    rw [hsame]
    exact wildcardReaches_names_iff parent base

theorem wildcardReaches_names_eq_webpki_of_non_leading_dot
    (dns base : List UInt8) (h : base.head? ≠ some dotByte) :
    wildcardReaches dns base .names = wildcardReaches dns base .webpki := by
  have hbeq : (base.head? == some dotByte) = false := beq_false_of_ne h
  simp [wildcardReaches, hbeq]

theorem wildcardReaches_lowerBytes (dns base : List UInt8) (reach : Reach) :
    wildcardReaches (lowerBytes dns) (lowerBytes base) reach = wildcardReaches dns base reach := by
  cases hsw : stripWildcardPrefix dns with
  | none =>
    have hsw' : stripWildcardPrefix (lowerBytes dns) = none := by
      cases dns with
      | nil => rfl
      | cons a xs =>
        cases xs with
        | nil => rfl
        | cons b rest =>
          simp only [stripWildcardPrefix, lowerBytes, List.map_cons] at hsw ⊢
          by_cases ha : a = starByte
          · subst ha
            by_cases hb : b = dotByte
            · subst hb; simp at hsw
            · have hb' : asciiToLower b ≠ dotByte := fun h => hb ((asciiToLower_eq_dot_iff b).mp h)
              simp [asciiToLower_star, beq_false_of_ne hb']
          · have ha' : asciiToLower a ≠ starByte := fun h => ha ((asciiToLower_eq_star_iff a).mp h)
            simp [beq_false_of_ne ha']
    simp [wildcardReaches, hsw, hsw']
  | some parent =>
    have hdns : dns = wildcardOf parent := by
      cases dns with
      | nil => simp [stripWildcardPrefix] at hsw
      | cons a xs =>
        cases xs with
        | nil => simp [stripWildcardPrefix] at hsw
        | cons b rest =>
          simp only [stripWildcardPrefix] at hsw
          split at hsw
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            injection hsw with hrest
            simp [wildcardOf, hcond.1, hcond.2, hrest]
          · contradiction
    subst hdns
    have hlow : lowerBytes (wildcardOf parent) = wildcardOf (lowerBytes parent) := by
      simp [wildcardOf, lowerBytes, asciiToLower_star, asciiToLower_dot]
    rw [hlow]
    apply Bool.eq_iff_iff.mpr
    have hexp : ∀ L, lowerBytes (expandWildcard L (lowerBytes parent)) =
                     lowerBytes (expandWildcard L parent) := fun L => by
      simp [expandWildcard, lowerBytes, asciiToLower_idempotent]
    have hexpDot : ∀ L, lowerBytes (dotByte :: expandWildcard L (lowerBytes parent)) =
                        lowerBytes (dotByte :: expandWildcard L parent) := fun L => by
      simp [expandWildcard, lowerBytes, asciiToLower_idempotent]
    cases reach with
    | names =>
      rw [wildcardReaches_names_iff, wildcardReaches_names_iff]
      constructor
      · rintro ⟨L, hraw, heq⟩
        refine ⟨L, hraw, ?_⟩
        change lowerBytes (lowerBytes base) = lowerBytes (expandWildcard L (lowerBytes parent)) at heq
        rw [lowerBytes_idempotent, hexp] at heq
        exact heq
      · rintro ⟨L, hraw, heq⟩
        refine ⟨L, hraw, ?_⟩
        change lowerBytes (lowerBytes base) = lowerBytes (expandWildcard L (lowerBytes parent))
        rw [lowerBytes_idempotent, hexp]
        exact heq
    | webpki =>
      rw [wildcardReaches_webpki_iff, wildcardReaches_webpki_iff]
      have hhead : (lowerBytes base).head? = some dotByte ↔ base.head? = some dotByte := by
        cases base with
        | nil => simp [lowerBytes]
        | cons b0 bs => simp [lowerBytes, asciiToLower_eq_dot_iff]
      constructor
      · rintro (⟨hnd, L, hraw, heq⟩ | ⟨hd, L, hnotin, heq⟩)
        · left
          refine ⟨fun h => hnd (hhead.mpr h), L, hraw, ?_⟩
          change lowerBytes (lowerBytes base) = lowerBytes (expandWildcard L (lowerBytes parent)) at heq
          rw [lowerBytes_idempotent, hexp] at heq
          exact heq
        · right
          refine ⟨hhead.mp hd, L, hnotin, ?_⟩
          change lowerBytes (lowerBytes base) = lowerBytes (dotByte :: expandWildcard L (lowerBytes parent)) at heq
          rw [lowerBytes_idempotent, hexpDot] at heq
          exact heq
      · rintro (⟨hnd, L, hraw, heq⟩ | ⟨hd, L, hnotin, heq⟩)
        · left
          refine ⟨fun h => hnd (hhead.mp h), L, hraw, ?_⟩
          change lowerBytes (lowerBytes base) = lowerBytes (expandWildcard L (lowerBytes parent))
          rw [lowerBytes_idempotent, hexp]
          exact heq
        · right
          refine ⟨hhead.mpr hd, L, hnotin, ?_⟩
          change lowerBytes (lowerBytes base) = lowerBytes (dotByte :: expandWildcard L (lowerBytes parent))
          rw [lowerBytes_idempotent, hexpDot]
          exact heq

/-!
## 4. Short-base invariance and long-base analysis for wildcard substitutions
-/

/-- For any base of length `≤ parent.length + 1`, every raw single-label substitution
    has the exact same `dnsWithin` verdict as `*.parent`. -/
theorem dnsWithin_expand_eq_wildcard_of_short
    {parent base L : List UInt8} (hL : RawLabel L) (hshort : base.length ≤ parent.length + 1) :
    dnsWithin (expandWildcard L parent) base = dnsWithin (wildcardOf parent) base := by
  rcases hL with ⟨hne, hnotin⟩
  cases base with
  | nil => simp [dnsWithin]
  | cons b0 bs =>
    have hlen_exp : (expandWildcard L parent).length = L.length + 1 + parent.length := by
      simp [expandWildcard]; omega
    have hlen_wc : (wildcardOf parent).length = 2 + parent.length := by
      simp [wildcardOf]; omega
    have hL_pos : L.length ≥ 1 := by
      cases L with
      | nil => contradiction
      | cons _ _ => simp
    have hnotlt_exp : ¬ (expandWildcard L parent).length < (b0 :: bs).length := by omega
    have hnotlt_wc : ¬ (wildcardOf parent).length < (b0 :: bs).length := by omega
    have hgt_exp : (expandWildcard L parent).length > (b0 :: bs).length := by omega
    have hgt_wc : (wildcardOf parent).length > (b0 :: bs).length := by omega
    simp only [dnsWithin, hnotlt_exp, hnotlt_wc, ↓reduceIte, hgt_exp, hgt_wc, decide_true,
               Bool.true_and]
    have htail_same :
        (expandWildcard L parent).drop ((expandWildcard L parent).length - (b0 :: bs).length) =
        (wildcardOf parent).drop ((wildcardOf parent).length - (b0 :: bs).length) := by
      have h1 : (expandWildcard L parent).length - (b0 :: bs).length =
                L.length + (parent.length + 1 - (b0 :: bs).length) := by omega
      have h2 : (wildcardOf parent).length - (b0 :: bs).length =
                1 + (parent.length + 1 - (b0 :: bs).length) := by omega
      rw [h1, h2]
      simp only [expandWildcard, wildcardOf]
      rw [drop_append_add]
      have hd2 : (starByte :: dotByte :: parent).drop (1 + (parent.length + 1 - (b0 :: bs).length)) =
                 (dotByte :: parent).drop (parent.length + 1 - (b0 :: bs).length) := by
        rw [Nat.add_comm 1]; rfl
      rw [hd2]
    by_cases hb0 : b0 = dotByte
    · subst hb0
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [htail_same]
    · have hb0_bne : (b0 != dotByte) = true := by simp [hb0]
      simp only [hb0_bne, Bool.true_and]
      by_cases heqlen : (b0 :: bs).length = parent.length + 1
      · have hoff_exp : (expandWildcard L parent).length - (b0 :: bs).length - 1 = L.length - 1 := by omega
        have hoff_wc : (wildcardOf parent).length - (b0 :: bs).length - 1 = 0 := by omega
        rw [hoff_exp, hoff_wc]
        have hlt_L : L.length - 1 < L.length := by omega
        have hlt_exp : L.length - 1 < (expandWildcard L parent).length := by omega
        have hbyte_exp : (expandWildcard L parent).getD (L.length - 1) 0 ≠ dotByte := by
          rw [getD_eq_getElem _ _ _ hlt_exp]
          simp only [expandWildcard, List.getElem_append_left hlt_L]
          exact fun h => hnotin (h ▸ List.getElem_mem hlt_L)
        have hbyte_wc : (wildcardOf parent).getD 0 0 ≠ dotByte := by
          simp [wildcardOf, List.getD, starByte, dotByte]
        have hb1 : ((expandWildcard L parent).getD (L.length - 1) 0 != dotByte) = true :=
          bne_iff_ne.mpr hbyte_exp
        have hb2 : ((wildcardOf parent).getD 0 0 != dotByte) = true :=
          bne_iff_ne.mpr hbyte_wc
        rw [hb1, hb2]
        rfl
      · let k := parent.length - (b0 :: bs).length
        have hoff_exp : (expandWildcard L parent).length - (b0 :: bs).length - 1 = L.length + k := by omega
        have hoff_wc : (wildcardOf parent).length - (b0 :: bs).length - 1 = k + 1 := by omega
        rw [hoff_exp, hoff_wc]
        have hlt_dp : k < (dotByte :: parent).length := by simp [k]; omega
        have hlt_exp : L.length + k < (expandWildcard L parent).length := by simp [expandWildcard, k]; omega
        have hlt_wc : k + 1 < (wildcardOf parent).length := by simp [wildcardOf, k]; omega
        have hsame_byte :
            (expandWildcard L parent).getD (L.length + k) 0 =
            (wildcardOf parent).getD (k + 1) 0 := by
          rw [getD_eq_getElem _ _ _ hlt_exp, getD_eq_getElem _ _ _ hlt_wc]
          simp only [expandWildcard, wildcardOf,
                     List.getElem_append_right (Nat.le_add_right L.length k),
                     Nat.add_sub_cancel_left]
          rfl
        rw [hsame_byte, htail_same]

/-- If `base` has length `≥ parent.length + 2` and a raw single-label substitution `L.parent`
    matches `base`, then `base` cannot start with `.` and must match `L.parent` verbatim (case-insensitively). -/
theorem dnsWithin_expand_long_base
    {parent base L : List UInt8} (hL : RawLabel L) (hlong : base.length ≥ parent.length + 2)
    (hmatch : dnsWithin (expandWildcard L parent) base = true) :
    base.head? ≠ some dotByte ∧ EqIc base (expandWildcard L parent) := by
  rcases hL with ⟨hne, hnotin⟩
  rw [dnsWithin_iff_spec] at hmatch
  cases base with
  | nil => simp at hlong
  | cons b0 bs =>
    simp only [DnsWithinSpec] at hmatch
    by_cases hb0 : b0 = dotByte
    · subst hb0
      simp only [↓reduceIte] at hmatch
      rcases hmatch with ⟨p, hp⟩
      have hlen := eqIc_length hp
      simp only [expandWildcard, List.length_append, List.length_cons] at hlen hlong
      have hp_lt_L : p.length < L.length := by omega
      have hp_lt_lhs : p.length < (expandWildcard L parent).length := by
        simp [expandWildcard]; omega
      have hp_lt_rhs : p.length < (p ++ dotByte :: bs).length := by simp
      have hdot_low := eqIc_getElem hp hp_lt_lhs hp_lt_rhs
      simp only [expandWildcard, List.getElem_append_left hp_lt_L,
                 List.getElem_append_right (Nat.le_refl p.length), Nat.sub_self,
                 List.getElem_cons_zero, asciiToLower_dot] at hdot_low
      have hLdot : L[p.length] = dotByte := (asciiToLower_eq_dot_iff _).mp hdot_low
      exact absurd (hLdot ▸ List.getElem_mem hp_lt_L) hnotin
    · simp only [hb0, ↓reduceIte] at hmatch
      rcases hmatch with heq | ⟨p, hp⟩
      · exact ⟨by simpa using hb0, eqIc_symm heq⟩
      · have hlen := eqIc_length hp
        simp only [expandWildcard, List.length_append, List.length_cons] at hlen hlong
        have hp_lt_L : p.length < L.length := by omega
        have hp_lt_lhs : p.length < (expandWildcard L parent).length := by
          simp [expandWildcard]; omega
        have hp_lt_rhs : p.length < (p ++ dotByte :: b0 :: bs).length := by simp
        have hdot_low := eqIc_getElem hp hp_lt_lhs hp_lt_rhs
        simp only [expandWildcard, List.getElem_append_left hp_lt_L,
                   List.getElem_append_right (Nat.le_refl p.length), Nat.sub_self,
                   List.getElem_cons_zero, asciiToLower_dot] at hdot_low
        have hLdot : L[p.length] = dotByte := (asciiToLower_eq_dot_iff _).mp hdot_low
        exact absurd (hLdot ▸ List.getElem_mem hp_lt_L) hnotin

/-- Leading-dot bases of length `≥ parent.length + 2` (like `.www.example.test` vs `*.example.test`)
    hold NO single-label expansion of `*.parent` and are rejected by both `dnsWithin` and
    `wildcardReaches ... .names`. -/
theorem leading_dot_long_base_unreachable_names
    {parent base : List UInt8} (hdot : base.head? = some dotByte)
    (hlong : base.length ≥ parent.length + 2) :
    (∀ L, RawLabel L → dnsWithin (expandWildcard L parent) base = false) ∧
    dnsWithin (wildcardOf parent) base = false ∧
    wildcardReaches (wildcardOf parent) base .names = false := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    cases hm : dnsWithin (expandWildcard L parent) base with
    | false => rfl
    | true => exact absurd hdot (dnsWithin_expand_long_base hL hlong hm).1
  · cases hm : dnsWithin (wildcardOf parent) base with
    | false => rfl
    | true =>
      have hwc : wildcardOf parent = expandWildcard [starByte] parent := rfl
      rw [hwc] at hm
      have hraw : RawLabel [starByte] := ⟨by simp, by decide⟩
      exact absurd hdot (dnsWithin_expand_long_base hraw hlong hm).1
  · have hbeq : (base.head? == some dotByte) = true := by simp [hdot]
    simp [wildcardReaches, wildcardOf, stripWildcardPrefix, hbeq]

/-!
## 5. Core Permitted Wildcard Equivalence (`∀ label`)
-/

/-- If `base` does not equal `*.parent` (case-insensitively) and has length `≥ parent.length + 2`,
    then `dnsWithin (*.parent) base = false`. -/
theorem dnsWithin_wildcard_false_of_long
    {parent base : List UInt8} (hlong : base.length ≥ parent.length + 2)
    (hne : ¬ EqIc base (wildcardOf parent)) :
    dnsWithin (wildcardOf parent) base = false := by
  cases hm : dnsWithin (wildcardOf parent) base with
  | false => rfl
  | true =>
    have hwc : wildcardOf parent = expandWildcard [starByte] parent := rfl
    rw [hwc] at hm
    have hraw : RawLabel [starByte] := ⟨by simp, by decide⟩
    exact absurd (dnsWithin_expand_long_base hraw hlong hm).2 hne

/-- Single-base permitted equivalence over `HostLikeLabel`:
    provided `base` is not literally `*.parent`, `*.parent` is within `base` iff every
    `host_like` single-label expansion `L.parent` is within `base`. -/
theorem dnsWithin_wildcard_iff_forall_hostLike
    {parent base : List UInt8} (hne : ¬ EqIc base (wildcardOf parent)) :
    dnsWithin (wildcardOf parent) base = true ↔
      ∀ L, HostLikeLabel L → dnsWithin (expandWildcard L parent) base = true := by
  constructor
  · intro h L hL
    by_cases hshort : base.length ≤ parent.length + 1
    · rw [dnsWithin_expand_eq_wildcard_of_short (hostLikeLabel_to_raw hL) hshort]
      exact h
    · have hlong : base.length ≥ parent.length + 2 := by omega
      rw [dnsWithin_wildcard_false_of_long hlong hne] at h
      contradiction
  · intro hall
    by_cases hshort : base.length ≤ parent.length + 1
    · have hL := hostLikeLabel_replicate_a (n := 1) (by omega)
      have h1 := hall _ hL
      rwa [dnsWithin_expand_eq_wildcard_of_short (hostLikeLabel_to_raw hL) hshort] at h1
    · exfalso
      have hlong : base.length ≥ parent.length + 2 := by omega
      let L : List UInt8 := List.replicate (base.length + 1) 97
      have hL : HostLikeLabel L := hostLikeLabel_replicate_a (by omega)
      have hmatch := hall L hL
      have heq := (dnsWithin_expand_long_base (hostLikeLabel_to_raw hL) hlong hmatch).2
      have hlen := eqIc_length heq
      simp only [L, expandWildcard, List.length_append, List.length_replicate, List.length_cons] at hlen
      omega

/-- Single-base permitted equivalence over `ConcreteLabel` (non-empty, dot-free, `*`-free). -/
theorem dnsWithin_wildcard_iff_forall_concrete
    {parent base : List UInt8} (hne : ¬ EqIc base (wildcardOf parent)) :
    dnsWithin (wildcardOf parent) base = true ↔
      ∀ L, ConcreteLabel L → dnsWithin (expandWildcard L parent) base = true := by
  constructor
  · intro h L hL
    by_cases hshort : base.length ≤ parent.length + 1
    · rw [dnsWithin_expand_eq_wildcard_of_short (concreteLabel_to_raw hL) hshort]
      exact h
    · rw [dnsWithin_wildcard_false_of_long (by omega) hne] at h
      contradiction
  · intro hall
    exact (dnsWithin_wildcard_iff_forall_hostLike hne).mpr fun L hL =>
      hall L (hostLikeLabel_to_concrete hL)

/-- Sharpness of the precondition: if a permitted constraint literally contains `*.parent`,
    `dnsWithin (*.parent) (*.parent) = true` yet no concrete (`*`-free) label matches it. -/
theorem wildcard_base_counterexample (parent : List UInt8) :
    dnsWithin (wildcardOf parent) (wildcardOf parent) = true ∧
    ∀ L, ConcreteLabel L → dnsWithin (expandWildcard L parent) (wildcardOf parent) = false := by
  constructor
  · rw [dnsWithin_iff_spec]
    simp only [wildcardOf, DnsWithinSpec]
    have hne : starByte ≠ dotByte := by decide
    simp [hne]
  · intro L hL
    cases hm : dnsWithin (expandWildcard L parent) (wildcardOf parent) with
    | false => rfl
    | true =>
      have hlong : (wildcardOf parent).length ≥ parent.length + 2 := by simp [wildcardOf]
      have heq := (dnsWithin_expand_long_base (concreteLabel_to_raw hL) hlong hm).2
      cases L with
      | nil => exact absurd rfl hL.1
      | cons l0 ls =>
        have h0 := eqIc_getElem heq (i := 0) (by simp [wildcardOf]) (by simp [expandWildcard])
        simp only [wildcardOf, expandWildcard, List.cons_append, List.getElem_cons_zero,
                   asciiToLower_star] at h0
        have hl0 : l0 = starByte := (asciiToLower_eq_star_iff l0).mp h0.symm
        have hmem : starByte ∈ l0 :: ls := by simp [hl0]
        exact False.elim (hL.2.2 hmem)

/-- Maximum base length across a parsed subtree list. -/
def maxBaseLen : List (List UInt8 × Bool) → Nat
  | [] => 0
  | (b, _) :: rest => max b.length (maxBaseLen rest)

theorem le_maxBaseLen {xs : List (List UInt8 × Bool)} {x : List UInt8 × Bool} (hx : x ∈ xs) :
    x.1.length ≤ maxBaseLen xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- **Multi-subtree Permitted Quantifier-Swap Theorem (`∀ L, ∃ b` ↔ `∃ b, ∀ L`)**:
    Over an arbitrary finite list of permitted subtrees (none literally `*.parent`),
    `*.parent` satisfies `permitted` iff every `host_like` single-label substitution `L.parent`
    satisfies `permitted`. Proved by constructing an unbounded fresh label longer than every base. -/
theorem permittedAllows_wildcard_iff_forall_hostLike
    {parent : List UInt8} {permitted : List (List UInt8 × Bool)}
    (hnoWc : ∀ x ∈ permitted, ¬ EqIc x.1 (wildcardOf parent)) :
    PermittedAllows (wildcardOf parent) permitted ↔
      ∀ L, HostLikeLabel L → PermittedAllows (expandWildcard L parent) permitted := by
  constructor
  · rintro (rfl | ⟨x, hx, hmatch⟩) L hL
    · left; rfl
    · right
      exact ⟨x, hx, (dnsWithin_wildcard_iff_forall_hostLike (hnoWc x hx)).mp hmatch L hL⟩
  · intro hall
    cases permitted with
    | nil => left; rfl
    | cons head tail =>
      right
      let perm := head :: tail
      let M := maxBaseLen perm
      let L : List UInt8 := List.replicate (M + 1) 97
      have hL : HostLikeLabel L := hostLikeLabel_replicate_a (by omega)
      have hres := hall L hL
      rcases hres with hnil | ⟨x, hx, hmatch⟩
      · simp at hnil
      · refine ⟨x, hx, ?_⟩
        by_cases hshort : x.1.length ≤ parent.length + 1
        · rwa [dnsWithin_expand_eq_wildcard_of_short (hostLikeLabel_to_raw hL) hshort] at hmatch
        · exfalso
          have hlong : x.1.length ≥ parent.length + 2 := by omega
          have heq := (dnsWithin_expand_long_base (hostLikeLabel_to_raw hL) hlong hmatch).2
          have hlen := eqIc_length heq
          have hxle : x.1.length ≤ M := le_maxBaseLen hx
          simp only [L, expandWildcard, List.length_append, List.length_replicate,
                     List.length_cons] at hlen
          omega

theorem permittedAllows_wildcard_iff_forall_raw
    {parent : List UInt8} {permitted : List (List UInt8 × Bool)}
    (hnoWc : ∀ x ∈ permitted, ¬ EqIc x.1 (wildcardOf parent)) :
    PermittedAllows (wildcardOf parent) permitted ↔
      ∀ L, RawLabel L → PermittedAllows (expandWildcard L parent) permitted := by
  constructor
  · rintro (rfl | ⟨x, hx, hmatch⟩) L hL
    · left; rfl
    · right
      refine ⟨x, hx, ?_⟩
      by_cases hshort : x.1.length ≤ parent.length + 1
      · rwa [dnsWithin_expand_eq_wildcard_of_short hL hshort]
      · rw [dnsWithin_wildcard_false_of_long (by omega) (hnoWc x hx)] at hmatch
        contradiction
  · intro hall
    exact (permittedAllows_wildcard_iff_forall_hostLike hnoWc).mpr fun L hL =>
      hall L (hostLikeLabel_to_raw hL)

/-!
## 6. Core Excluded Wildcard Equivalence (`∃ label`) — `Reach.names` & `Reach.webpki`
-/

/-- **Single-base Excluded Equivalence (`Reach.names`, over `RawLabel`) — unconditional**:
    `dnsWithin (*.parent) base || wildcardReaches (*.parent) base .names` holds iff
    there exists a raw single label `L` whose expansion `L.parent` falls inside `base`. -/
theorem excluded_wildcard_names_iff_exists_raw (parent base : List UInt8) :
    (dnsWithin (wildcardOf parent) base || wildcardReaches (wildcardOf parent) base .names) = true ↔
      ∃ L, RawLabel L ∧ dnsWithin (expandWildcard L parent) base = true := by
  simp only [Bool.or_eq_true]
  constructor
  · rintro (hwithin | hreaches)
    · by_cases hshort : base.length ≤ parent.length + 1
      · have hL := hostLikeLabel_to_raw (hostLikeLabel_replicate_a (n := 1) (by omega))
        refine ⟨_, hL, ?_⟩
        rwa [dnsWithin_expand_eq_wildcard_of_short hL hshort]
      · have hwc : wildcardOf parent = expandWildcard [starByte] parent := rfl
        have hraw : RawLabel [starByte] := ⟨by simp, by decide⟩
        exact ⟨[starByte], hraw, hwc ▸ hwithin⟩
    · rcases (wildcardReaches_names_iff parent base).mp hreaches with ⟨L, hraw, heq⟩
      refine ⟨L, hraw, ?_⟩
      rw [dnsWithin_iff_spec]
      cases base with
      | nil => trivial
      | cons b0 bs =>
        simp only [DnsWithinSpec]
        by_cases hb0 : b0 = dotByte
        · subst hb0
          simp only [↓reduceIte]
          exact ⟨[], eqIc_symm heq⟩
        · simp only [hb0, ↓reduceIte]
          left; exact eqIc_symm heq
  · rintro ⟨L, hraw, hmatch⟩
    by_cases hshort : base.length ≤ parent.length + 1
    · left
      rwa [dnsWithin_expand_eq_wildcard_of_short hraw hshort] at hmatch
    · right
      have hlong : base.length ≥ parent.length + 2 := by omega
      have ⟨_, heq⟩ := dnsWithin_expand_long_base hraw hlong hmatch
      exact (wildcardReaches_names_iff parent base).mpr ⟨L, hraw, heq⟩

/-- **Unconditional Excluded Soundness over `HostLikeLabel`**:
    if ANY `host_like` single-label expansion `L.parent` falls inside an excluded base,
    `dnsWithin || wildcardReaches ... .names` refuses `*.parent`. -/
theorem excluded_wildcard_names_sound_hostLike (parent base : List UInt8) :
    (∃ L, HostLikeLabel L ∧ dnsWithin (expandWildcard L parent) base = true) →
      (dnsWithin (wildcardOf parent) base || wildcardReaches (wildcardOf parent) base .names) = true := by
  rintro ⟨L, hL, hmatch⟩
  exact (excluded_wildcard_names_iff_exists_raw parent base).mpr ⟨L, hostLikeLabel_to_raw hL, hmatch⟩

/-- Exact excluded equivalence over `HostLikeLabel` when `base` itself has a valid leading
    `HostLikeLabel` (or is short `≤ parent.length + 1`). -/
theorem excluded_wildcard_names_iff_exists_hostLike
    {parent base : List UInt8}
    (hvalid : base.length ≤ parent.length + 1 ∨
              ∃ L0 suf, base = L0 ++ dotByte :: suf ∧ HostLikeLabel L0) :
    (dnsWithin (wildcardOf parent) base || wildcardReaches (wildcardOf parent) base .names) = true ↔
      ∃ L, HostLikeLabel L ∧ dnsWithin (expandWildcard L parent) base = true := by
  constructor
  · intro h
    rcases (excluded_wildcard_names_iff_exists_raw parent base).mp h with ⟨L, hraw, hmatch⟩
    rcases hvalid with hshort | ⟨L0, suf, rfl, hL0⟩
    · have hLa := hostLikeLabel_replicate_a (n := 1) (by omega)
      refine ⟨_, hLa, ?_⟩
      rw [dnsWithin_expand_eq_wildcard_of_short (hostLikeLabel_to_raw hLa) hshort]
      rwa [dnsWithin_expand_eq_wildcard_of_short hraw hshort] at hmatch
    · by_cases hshort : (L0 ++ dotByte :: suf).length ≤ parent.length + 1
      · have hLa := hostLikeLabel_replicate_a (n := 1) (by omega)
        refine ⟨_, hLa, ?_⟩
        rw [dnsWithin_expand_eq_wildcard_of_short (hostLikeLabel_to_raw hLa) hshort]
        rwa [dnsWithin_expand_eq_wildcard_of_short hraw hshort] at hmatch
      · have hlong : (L0 ++ dotByte :: suf).length ≥ parent.length + 2 := by omega
        have ⟨_, heq⟩ := dnsWithin_expand_long_base hraw hlong hmatch
        have hL0_raw := hostLikeLabel_to_raw hL0
        have hlen_L : L0.length = L.length := Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hlt1 : L0.length < (L0 ++ dotByte :: suf).length := by simp
            have hlt2 : L0.length < (expandWildcard L parent).length := by
              simp [expandWildcard]; omega
            have h1 := eqIc_getElem heq hlt1 hlt2
            simp only [expandWildcard, List.getElem_append_right (Nat.le_refl L0.length),
                       Nat.sub_self, List.getElem_cons_zero, asciiToLower_dot,
                       List.getElem_append_left hlt] at h1
            have hLdot : L[L0.length] = dotByte := (asciiToLower_eq_dot_iff _).mp h1.symm
            exact hraw.2 (hLdot ▸ List.getElem_mem hlt)
          · have hlt1 : L.length < (L0 ++ dotByte :: suf).length := by simp; omega
            have hlt2 : L.length < (expandWildcard L parent).length := by simp [expandWildcard]
            have h1 := eqIc_getElem heq hlt1 hlt2
            simp only [expandWildcard, List.getElem_append_left hgt,
                       List.getElem_append_right (Nat.le_refl L.length), Nat.sub_self,
                       List.getElem_cons_zero, asciiToLower_dot] at h1
            have hL0dot : L0[L.length] = dotByte := (asciiToLower_eq_dot_iff _).mp h1
            exact hL0_raw.2 (hL0dot ▸ List.getElem_mem hgt)
        have hdrop := eqIc_drop (L0.length + 1) heq
        have hd1 : (L0 ++ dotByte :: suf).drop (L0.length + 1) = suf := by
          rw [drop_append_add]; rfl
        have hd2 : (expandWildcard L parent).drop (L0.length + 1) = parent := by
          simp only [expandWildcard, hlen_L]
          rw [drop_append_add]; rfl
        rw [hd1, hd2] at hdrop
        refine ⟨L0, hL0, ?_⟩
        rw [dnsWithin_iff_spec]
        cases hL0_eq : L0 with
        | nil => exact absurd hL0_eq hL0_raw.1
        | cons c0 cs =>
          have hc0 : c0 ≠ dotByte := fun h => hL0_raw.2 (by simp [hL0_eq, h])
          simp only [List.cons_append, DnsWithinSpec, hc0, ↓reduceIte]
          left
          simp only [expandWildcard, List.cons_append]
          exact eqIc_append (eqIc_refl (c0 :: cs)) (eqIc_append (eqIc_refl [dotByte]) (eqIc_symm hdrop))
  · exact excluded_wildcard_names_sound_hostLike parent base

/-!
## 7. Structural characterization of `hostLike` and wildcard expansion closure
-/

/-- Helper predicate describing the per-index invariant checked by `hostLikeAux`. -/
def ValidHostIdx (name : List UInt8) (i : Nat) (hi : i < name.length) : Prop :=
  let b := name[i]
  let last := name.length - 1
  (isAsciiAlphanumeric b = true ∨ b = underscoreByte) ∨
  (0 < i ∧ i < last ∧ b = hyphenByte) ∨
  (0 < i ∧ i < last ∧ b = dotByte ∧
    name.getD (i + 1) 0 ≠ dotByte ∧
    name.getD (i + 1) 0 ≠ hyphenByte ∧
    name.getD (i - 1) 0 ≠ hyphenByte)

theorem hostLikeAux_iff (name : List UInt8) (idx : Nat) :
    hostLikeAux name (name.length - 1) idx = true ↔
      ∀ i (hi : i < name.length), idx ≤ i → ValidHostIdx name i hi := by
  induction hn : name.length - idx generalizing idx with
  | zero =>
    unfold hostLikeAux
    have hnotlt : ¬ idx < name.length := by omega
    simp only [hnotlt, ↓reduceDIte, true_iff]
    intro i hi hle; omega
  | succ k ih =>
    have hlt : idx < name.length := by omega
    have hstep : name.length - (idx + 1) = k := by omega
    unfold hostLikeAux
    simp only [hlt, ↓reduceDIte]
    by_cases h1 : isAsciiAlphanumeric name[idx] = true ∨ name[idx] = underscoreByte
    · have h1b : (isAsciiAlphanumeric name[idx] || name[idx] == underscoreByte) = true := by
        rcases h1 with ha | hu
        · simp [ha]
        · simp [hu]
      simp only [h1b, ↓reduceIte]
      rw [ih (idx + 1) hstep]
      constructor
      · intro hall i hi hle
        by_cases heq : i = idx
        · subst heq; exact Or.inl h1
        · exact hall i hi (by omega)
      · intro hall i hi hle
        exact hall i hi (by omega)
    · have h1b : (isAsciiAlphanumeric name[idx] || name[idx] == underscoreByte) = false := by
        cases ha : isAsciiAlphanumeric name[idx] <;> cases hu : (name[idx] == underscoreByte)
        · rfl
        · exact absurd (Or.inr (beq_iff_eq.mp hu)) h1
        · exact absurd (Or.inl ha) h1
        · exact absurd (Or.inl ha) h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 0 < idx ∧ idx < name.length - 1 ∧ name[idx] = hyphenByte
      · have h2b : (decide (idx > 0 && idx < name.length - 1) && (name[idx] == hyphenByte)) = true := by
          simp [h2.1, h2.2.1, h2.2.2]
        simp only [h2b, ↓reduceIte]
        rw [ih (idx + 1) hstep]
        constructor
        · intro hall i hi hle
          by_cases heq : i = idx
          · subst heq; exact Or.inr (Or.inl h2)
          · exact hall i hi (by omega)
        · intro hall i hi hle
          exact hall i hi (by omega)
      · have h2b : (decide (idx > 0 && idx < name.length - 1) && (name[idx] == hyphenByte)) = false := by
          cases hc : decide (idx > 0 && idx < name.length - 1) <;> cases hh : (name[idx] == hyphenByte)
          · rfl
          · rfl
          · rfl
          · simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc hh
            exact absurd ⟨hc.1, hc.2, hh⟩ h2
        simp only [h2b, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : 0 < idx ∧ idx < name.length - 1 ∧ name[idx] = dotByte ∧
                      name.getD (idx + 1) 0 ≠ dotByte ∧
                      name.getD (idx + 1) 0 ≠ hyphenByte ∧
                      name.getD (idx - 1) 0 ≠ hyphenByte
        · have h3b : (decide (idx > 0 && idx < name.length - 1) && (name[idx] == dotByte) &&
                      (name.getD (idx + 1) 0 != dotByte) &&
                      (name.getD (idx + 1) 0 != hyphenByte) &&
                      (name.getD (idx - 1) 0 != hyphenByte)) = true := by
            have hd1 : (name.getD (idx + 1) 0 != dotByte) = true := bne_iff_ne.mpr h3.2.2.2.1
            have hd2 : (name.getD (idx + 1) 0 != hyphenByte) = true := bne_iff_ne.mpr h3.2.2.2.2.1
            have hd3 : (name.getD (idx - 1) 0 != hyphenByte) = true := bne_iff_ne.mpr h3.2.2.2.2.2
            rw [hd1, hd2, hd3]
            simp [h3.1, h3.2.1, h3.2.2.1]
          simp only [h3b, ↓reduceIte]
          rw [ih (idx + 1) hstep]
          constructor
          · intro hall i hi hle
            by_cases heq : i = idx
            · subst heq; exact Or.inr (Or.inr h3)
            · exact hall i hi (by omega)
          · intro hall i hi hle
            exact hall i hi (by omega)
        · have h3b : (decide (idx > 0 && idx < name.length - 1) && (name[idx] == dotByte) &&
                      (name.getD (idx + 1) 0 != dotByte) &&
                      (name.getD (idx + 1) 0 != hyphenByte) &&
                      (name.getD (idx - 1) 0 != hyphenByte)) = false := by
            cases hval : (decide (idx > 0 && idx < name.length - 1) && (name[idx] == dotByte) &&
                          (name.getD (idx + 1) 0 != dotByte) &&
                          (name.getD (idx + 1) 0 != hyphenByte) &&
                          (name.getD (idx - 1) 0 != hyphenByte))
            · rfl
            · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hval
              exact absurd ⟨hval.1.1.1.1.1, hval.1.1.1.1.2, hval.1.1.1.2, hval.1.1.2, hval.1.2, hval.2⟩ h3
          simp only [h3b, Bool.false_eq_true, ↓reduceIte, false_iff]
          intro hall
          have hv := hall idx hlt (Nat.le_refl _)
          rcases hv with hv1 | hv2 | hv3
          · exact h1 hv1
          · exact h2 hv2
          · exact h3 hv3

theorem hostLike_iff_validIdx (name : List UInt8) :
    hostLike name = true ↔
      (∀ i (hi : i < name.length), ValidHostIdx name i hi) ∧ name ≠ [] := by
  unfold hostLike
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, hostLikeAux_iff]
  constructor
  · rintro ⟨hne, hall⟩
    exact ⟨fun i hi => hall i hi (Nat.zero_le _), hne⟩
  · rintro ⟨hall, hne⟩
    exact ⟨hne, fun i hi _ => hall i hi⟩

/-- Any single `HostLikeLabel` (such as `localhost`) is `hostLike`. -/
theorem hostLike_of_label {l : List UInt8} (hl : HostLikeLabel l) :
    hostLike l = true := by
  have hl_pos : l.length ≥ 1 := by
    cases l with
    | nil => exact absurd rfl hl.1
    | cons _ _ => simp
  have hl_first_ne_hyp : l[0]'(by omega) ≠ hyphenByte := by
    cases l with
    | nil => exact absurd rfl hl.1
    | cons b0 rest =>
      intro heq
      exact hl.2.2.1 (by simpa using congrArg some heq)
  have hl_last_ne_hyp : l[l.length - 1]'(by omega) ≠ hyphenByte := by
    intro heq
    have hgl : l.getLast? = some l[l.length - 1] := by
      rw [List.getLast?_eq_getElem?]
      have hlt : l.length - 1 < l.length := by omega
      simp [hlt]
    rw [heq] at hgl
    exact hl.2.2.2 hgl
  rw [hostLike_iff_validIdx]
  refine ⟨fun i hi => ?_, hl.1⟩
  rcases hl.2.1 l[i] (List.getElem_mem hi) with ha | hu | hh
  · exact Or.inl (Or.inl ha)
  · exact Or.inl (Or.inr hu)
  · right; left
    have h0 : 0 < i := by
      cases i with
      | zero => exact absurd hh hl_first_ne_hyp
      | succ _ => omega
    have hlast : i < l.length - 1 := by
      by_cases heq : i = l.length - 1
      · subst heq; exact absurd hh hl_last_ne_hyp
      · omega
    exact ⟨h0, hlast, hh⟩

/-- Any `HostLikeLabel` joined with `.` onto a `HostLikeLabel` or `hostLike` parent produces a `hostLike` name. -/
theorem hostLike_cons_label {l suf : List UInt8} (hl : HostLikeLabel l)
    (hsuf : HostLikeLabel suf ∨ hostLike suf = true) :
    hostLike (l ++ dotByte :: suf) = true := by
  have hl_pos : l.length ≥ 1 := by
    cases l with
    | nil => exact absurd rfl hl.1
    | cons _ _ => simp
  have hsuf_pos : suf.length ≥ 1 := by
    rcases hsuf with hL | hH
    · cases suf with
      | nil => exact absurd rfl hL.1
      | cons _ _ => simp
    · have ⟨_, hne⟩ := (hostLike_iff_validIdx suf).mp hH
      cases suf with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
  have hl_first_ne_hyp : l[0]'(by omega) ≠ hyphenByte := by
    cases l with
    | nil => exact absurd rfl hl.1
    | cons a as => simpa using hl.2.2.1
  have hl_last_ne_hyp : l[l.length - 1]'(by omega) ≠ hyphenByte := by
    have hgl : l.getLast? = some (l[l.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      have hsub : l.length - 1 < l.length := by omega
      simp [hsub]
    intro heq
    rw [heq] at hgl
    exact hl.2.2.2 hgl
  have hsuf_first_valid : suf[0]'(by omega) ≠ dotByte ∧ suf[0]'(by omega) ≠ hyphenByte := by
    rcases hsuf with hL | hH
    · refine ⟨hostLikeByte_ne_dot (hL.2.1 _ (List.getElem_mem _)), ?_⟩
      cases suf with
      | nil => exact absurd rfl hL.1
      | cons a as => simpa using hL.2.2.1
    · have hv0 := ((hostLike_iff_validIdx suf).mp hH).1 0 (by omega)
      rcases hv0 with (han | hu) | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · exact ⟨isAsciiAlphanumeric_ne_dot han, isAsciiAlphanumeric_ne_hyphen han⟩
      · exact ⟨by rw [hu]; decide, by rw [hu]; decide⟩
      · omega
      · omega
  have hlen_tot : (l ++ dotByte :: suf).length = l.length + 1 + suf.length := by simp; omega
  have h1 : ∀ i (hi : i < (l ++ dotByte :: suf).length), ValidHostIdx (l ++ dotByte :: suf) i hi := by
    intro i hi
    by_cases hilt : i < l.length
    · have hb : (l ++ dotByte :: suf)[i] = l[i] := List.getElem_append_left hilt
      have hbyte := hl.2.1 l[i] (List.getElem_mem hilt)
      rcases hbyte with ha | hu | hh
      · exact Or.inl (Or.inl (by simpa [hb] using ha))
      · exact Or.inl (Or.inr (by simpa [hb] using hu))
      · right; left
        have hi0 : 0 < i := Classical.byContradiction fun h0 => by
          have : i = 0 := by omega
          subst this
          exact hl_first_ne_hyp hh
        exact ⟨hi0, by omega, by simpa [hb] using hh⟩
    · by_cases hieq : i = l.length
      · subst hieq
        right; right
        refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
        · simp
        · rw [getD_eq_getElem _ _ _ (by omega)]
          have : (l ++ dotByte :: suf)[l.length + 1]'(by omega) = suf[0]'(by omega) := by
            rw [List.getElem_append_right (by omega)]
            have : l.length + 1 - l.length = 1 := by omega
            simp [this]
          rw [this]
          exact hsuf_first_valid.1
        · rw [getD_eq_getElem _ _ _ (by omega)]
          have : (l ++ dotByte :: suf)[l.length + 1]'(by omega) = suf[0]'(by omega) := by
            rw [List.getElem_append_right (by omega)]
            have : l.length + 1 - l.length = 1 := by omega
            simp [this]
          rw [this]
          exact hsuf_first_valid.2
        · rw [getD_eq_getElem _ _ _ (by omega)]
          rw [List.getElem_append_left (by omega)]
          exact hl_last_ne_hyp
      · let j := i - (l.length + 1)
        have hj_lt : j < suf.length := by omega
        have hb : (l ++ dotByte :: suf)[i] = suf[j] := by
          rw [List.getElem_append_right (by omega)]
          have : i - l.length = j + 1 := by omega
          simp [this]
        rcases hsuf with hL | hH
        · have hbyte := hL.2.1 suf[j] (List.getElem_mem hj_lt)
          rcases hbyte with ha | hu | hh
          · exact Or.inl (Or.inl (by simpa [hb] using ha))
          · exact Or.inl (Or.inr (by simpa [hb] using hu))
          · right; left
            have hj_last : j < suf.length - 1 := Classical.byContradiction fun hge => by
              have hjeq : j = suf.length - 1 := by omega
              have hgl : suf.getLast? = some (suf[j]'hj_lt) := by
                rw [List.getLast?_eq_getElem?]
                have hsub : suf.length - 1 < suf.length := by omega
                simp [hjeq, hsub]
              rw [hh] at hgl
              exact hL.2.2.2 hgl
            exact ⟨by omega, by omega, by simpa [hb] using hh⟩
        · have hvj := ((hostLike_iff_validIdx suf).mp hH).1 j hj_lt
          rcases hvj with ha | ⟨h0, hlast, hh⟩ | ⟨h0, hlast, hd, hn1, hn2, hn3⟩
          · exact Or.inl (by simpa [hb] using ha)
          · exact Or.inr (Or.inl ⟨by omega, by omega, by simpa [hb] using hh⟩)
          · right; right
            refine ⟨by omega, by omega, by simpa [hb] using hd, ?_, ?_, ?_⟩
            · rw [getD_eq_getElem _ _ _ (by omega)]
              have hnext : (l ++ dotByte :: suf)[i + 1]'(by omega) = suf[j + 1]'(by omega) := by
                rw [List.getElem_append_right (by omega)]
                have : i + 1 - l.length = j + 1 + 1 := by omega
                simp [this]
              rw [hnext, ← getD_eq_getElem suf (j + 1) 0 (by omega)]
              exact hn1
            · rw [getD_eq_getElem _ _ _ (by omega)]
              have hnext : (l ++ dotByte :: suf)[i + 1]'(by omega) = suf[j + 1]'(by omega) := by
                rw [List.getElem_append_right (by omega)]
                have : i + 1 - l.length = j + 1 + 1 := by omega
                simp [this]
              rw [hnext, ← getD_eq_getElem suf (j + 1) 0 (by omega)]
              exact hn2
            · rw [getD_eq_getElem _ _ _ (by omega)]
              have hprev : (l ++ dotByte :: suf)[i - 1]'(by omega) = suf[j - 1]'(by omega) := by
                rw [List.getElem_append_right (by omega)]
                have : i - 1 - l.length = j - 1 + 1 := by omega
                simp [this]
              rw [hprev, ← getD_eq_getElem suf (j - 1) 0 (by omega)]
              exact hn3
  rw [hostLike_iff_validIdx]
  refine ⟨h1, by simp⟩

/-- **Wildcard expansion preserves `host_like`**:
    if `parent` is `host_like` (as required by `leaf_common_names`) and `L` is any
    `HostLikeLabel`, then `L.parent` is `host_like`. -/
theorem hostLike_expandWildcard {L parent : List UInt8}
    (hL : HostLikeLabel L) (hp : hostLike parent = true) :
    hostLike (expandWildcard L parent) = true :=
  hostLike_cons_label hL (Or.inr hp)

/-- Reverse direction of `hostLike_iff_spec`: joining `≥ 1` `HostLikeLabel`s with `.` is `hostLike`. -/
theorem hostLike_of_spec {name : List UInt8} (h : HostLikeSpec name) :
    hostLike name = true := by
  rcases h with ⟨ls, hlen, hall, rfl⟩
  induction ls with
  | nil => simp at hlen
  | cons l rest ih =>
    cases rest with
    | nil =>
      simp only [joinLabels]
      exact hostLike_of_label (hall l (by simp))
    | cons l2 rest2 =>
      have htail : hostLike (joinLabels (l2 :: rest2)) = true :=
        ih (by simp) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      simp only [joinLabels]
      exact hostLike_cons_label (hall l (by simp)) (Or.inr htail)

theorem firstPos_eq_none_implies_not_mem {α : Type} [BEq α] [LawfulBEq α] (a : α) (xs : List α)
    (h : firstPos (· == a) xs = none) : a ∉ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [firstPos] at h
    by_cases hy : y = a
    · subst hy; simp at h
    · have hyb : (y == a) = false := beq_false_of_ne hy
      simp only [hyb, Bool.false_eq_true, ↓reduceIte] at h
      have hsub : firstPos (· == a) ys = none := by
        cases hf : firstPos (· == a) ys with
        | none => rfl
        | some _ => simp [hf] at h
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hy rfl
      · exact ih hsub hm'

/-- Forward direction of `hostLike_iff_spec`: any `hostLike` byte slice splits into `≥ 1`
    `HostLikeLabel`s joined by `.`. -/
theorem hostLike_to_spec {name : List UInt8} (h : hostLike name = true) :
    HostLikeSpec name := by
  have hgen : ∀ n (bs : List UInt8), bs.length ≤ n → bs ≠ [] →
      (∀ i (hi : i < bs.length), ValidHostIdx bs i hi) →
      ∃ ls, ls.length ≥ 1 ∧ (∀ l ∈ ls, HostLikeLabel l) ∧ bs = joinLabels ls ∧
            ((∃ i, ∃ (hi : i < bs.length), bs[i] = dotByte) → ls.length ≥ 2) := by
    intro n
    induction n with
    | zero =>
      intro bs hle hne
      cases bs with
      | nil => contradiction
      | cons _ _ => simp at hle
    | succ n ih =>
      intro bs hle hne hvalid
      cases hfp : firstPos (· == dotByte) bs with
      | none =>
        have hnotin_bs : dotByte ∉ bs := firstPos_eq_none_implies_not_mem dotByte bs hfp
        have hnodot : ∀ i (hi : i < bs.length), bs[i] ≠ dotByte := fun i hi heq =>
          hnotin_bs (heq ▸ List.getElem_mem hi)
        have hlabel : HostLikeLabel bs := by
          refine ⟨hne, ?_, ?_, ?_⟩
          · intro b hb
            rw [List.mem_iff_getElem] at hb
            rcases hb with ⟨i, hi, rfl⟩
            rcases hvalid i hi with (ha | hu) | ⟨_, _, hh⟩ | ⟨_, _, hd, _⟩
            · exact Or.inl ha
            · exact Or.inr (Or.inl hu)
            · exact Or.inr (Or.inr hh)
            · exact absurd hd (hnodot i hi)
          · cases hbe : bs with
            | nil => contradiction
            | cons b0 rest =>
              have hv0 := hvalid 0 (by simp [hbe])
              simp only [List.head?_cons, ne_eq, Option.some.injEq]
              rcases hv0 with (ha | hu) | ⟨h0, _⟩ | ⟨h0, _⟩
              · simp only [hbe, List.getElem_cons_zero] at ha
                exact isAsciiAlphanumeric_ne_hyphen ha
              · simp only [hbe, List.getElem_cons_zero] at hu
                rw [hu]; decide
              · omega
              · omega
          · have hpos : bs.length ≥ 1 := by
              cases bs with | nil => contradiction | cons _ _ => simp
            have hlast_lt : bs.length - 1 < bs.length := by omega
            have hgl : bs.getLast? = some bs[bs.length - 1] := by
              rw [List.getLast?_eq_getElem?]
              simp [hlast_lt]
            rw [hgl]
            have hv := hvalid (bs.length - 1) hlast_lt
            rcases hv with (ha | hu) | ⟨_, hlt, _⟩ | ⟨_, hlt, _⟩
            · intro heq; injection heq with heq
              exact isAsciiAlphanumeric_ne_hyphen ha heq
            · intro heq; injection heq with heq
              rw [hu] at heq; revert heq; decide
            · omega
            · omega
        refine ⟨[bs], by simp, by simp [hlabel], rfl, ?_⟩
        rintro ⟨i, hi, hd⟩
        exact absurd hd (hnodot i hi)
      | some d =>
        rcases (firstPos_eq_some_iff dotByte bs d).mp hfp with ⟨pre, suf, hbs, hprelen, hnotin⟩
        have hlen_bs : bs.length = pre.length + 1 + suf.length := by rw [hbs]; simp; omega
        have hd_lt : d < bs.length := by omega
        have hdot_at : bs[d] = dotByte := by
          simp [hbs, hprelen]
        have hvd := hvalid d hd_lt
        have hdot_cond : 0 < d ∧ d < bs.length - 1 ∧
                         bs.getD (d + 1) 0 ≠ dotByte ∧
                         bs.getD (d + 1) 0 ≠ hyphenByte ∧
                         bs.getD (d - 1) 0 ≠ hyphenByte := by
          rcases hvd with (ha | hu) | ⟨_, _, hh⟩ | ⟨h0, hlast, _, hn1, hn2, hn3⟩
          · exact absurd hdot_at (isAsciiAlphanumeric_ne_dot ha)
          · exfalso; rw [hdot_at] at hu; revert hu; decide
          · exfalso; rw [hdot_at] at hh; revert hh; decide
          · exact ⟨h0, hlast, hn1, hn2, hn3⟩
        have hpre_ne : pre ≠ [] := by
          intro h; rw [h] at hprelen; simp at hprelen; omega
        have hsuf_ne : suf ≠ [] := by
          intro h; rw [h] at hlen_bs; simp at hlen_bs; omega
        have hpre_label : HostLikeLabel pre := by
          refine ⟨hpre_ne, ?_, ?_, ?_⟩
          · intro b hb
            rw [List.mem_iff_getElem] at hb
            rcases hb with ⟨i, hi, rfl⟩
            have hi_bs : i < bs.length := by omega
            have hbi : bs[i] = pre[i] := by
              have : (pre ++ dotByte :: suf)[i]'(by simp; omega) = pre[i] := List.getElem_append_left hi
              simpa [hbs] using this
            rcases hvalid i hi_bs with (ha | hu) | ⟨_, _, hh⟩ | ⟨_, _, hd, _⟩
            · exact Or.inl (by simpa [hbi] using ha)
            · exact Or.inr (Or.inl (by simpa [hbi] using hu))
            · exact Or.inr (Or.inr (by simpa [hbi] using hh))
            · rw [hbi] at hd
              exact absurd (hd ▸ List.getElem_mem hi) hnotin
          · cases hpe : pre with
            | nil => contradiction
            | cons p0 ps =>
              have hv0 := hvalid 0 (by omega)
              have hb0 : bs[0]'(by omega) = p0 := by
                simp [hbs, hpe]
              simp only [List.head?_cons, ne_eq, Option.some.injEq]
              rcases hv0 with (ha | hu) | ⟨h0, _⟩ | ⟨h0, _⟩
              · rw [hb0] at ha; exact isAsciiAlphanumeric_ne_hyphen ha
              · rw [hb0] at hu; rw [hu]; decide
              · omega
              · omega
          · have hgl : pre.getLast? = some (pre[pre.length - 1]'(by omega)) := by
              rw [List.getLast?_eq_getElem?]
              have hsub : pre.length - 1 < pre.length := by omega
              simp [hsub]
            rw [hgl]
            intro heq; injection heq with heq
            have hlt_bs : d - 1 < bs.length := by omega
            have hprev : bs.getD (d - 1) 0 = pre[pre.length - 1]'(by omega) := by
              rw [getD_eq_getElem _ _ _ hlt_bs]
              have : (pre ++ dotByte :: suf)[pre.length - 1]'(by simp; omega) =
                     pre[pre.length - 1]'(by omega) := List.getElem_append_left (by omega)
              simpa [hbs, hprelen] using this
            rw [← hprev] at heq
            exact hdot_cond.2.2.2.2 heq
        have hsuf_valid : ∀ j (hj : j < suf.length), ValidHostIdx suf j hj := by
          intro j hj
          have hi_bs : d + 1 + j < bs.length := by omega
          have hbij : bs[d + 1 + j]'hi_bs = suf[j]'hj := by
            have : (pre ++ dotByte :: suf)[pre.length + 1 + j]'(by simp; omega) = suf[j]'hj := by
              rw [List.getElem_append_right (by omega)]
              have : pre.length + 1 + j - pre.length = j + 1 := by omega
              simp [this]
            simpa [hbs, hprelen] using this
          have hlast_eq : bs.length - 1 = d + 1 + (suf.length - 1) := by omega
          rcases hvalid (d + 1 + j) hi_bs with (ha | hu) | ⟨_, hlast, hh⟩ | ⟨_, hlast, hd, hn1, hn2, hn3⟩
          · exact Or.inl (Or.inl (by simpa [hbij] using ha))
          · exact Or.inl (Or.inr (by simpa [hbij] using hu))
          · right; left
            have hj0 : 0 < j := Classical.byContradiction fun h0 => by
              have : j = 0 := by omega
              subst this
              have hgd : bs.getD (d + 1) 0 = hyphenByte := by
                rw [getD_eq_getElem _ _ _ (by omega)]
                simpa using hh
              exact hdot_cond.2.2.2.1 hgd
            exact ⟨hj0, by omega, by simpa [hbij] using hh⟩
          · right; right
            have hj0 : 0 < j := Classical.byContradiction fun h0 => by
              have : j = 0 := by omega
              subst this
              have hgd : bs.getD (d + 1) 0 = dotByte := by
                rw [getD_eq_getElem _ _ _ (by omega)]
                simpa using hd
              exact hdot_cond.2.2.1 hgd
            have hnext : bs.getD (d + 1 + j + 1) 0 = suf.getD (j + 1) 0 := by
              rw [getD_eq_getElem _ _ _ (by omega), getD_eq_getElem _ _ _ (by omega)]
              have : (pre ++ dotByte :: suf)[pre.length + 1 + j + 1]'(by simp; omega) =
                     suf[j + 1]'(by omega) := by
                rw [List.getElem_append_right (by omega)]
                have : pre.length + 1 + j + 1 - pre.length = j + 1 + 1 := by omega
                simp [this]
              simpa [hbs, hprelen] using this
            have hprev : bs.getD (d + 1 + j - 1) 0 = suf.getD (j - 1) 0 := by
              rw [getD_eq_getElem _ _ _ (by omega), getD_eq_getElem _ _ _ (by omega)]
              have : (pre ++ dotByte :: suf)[pre.length + 1 + j - 1]'(by simp; omega) =
                     suf[j - 1]'(by omega) := by
                rw [List.getElem_append_right (by omega)]
                cases j with
                | zero => omega
                | succ j' =>
                  have hdiff : pre.length + 1 + j' - pre.length = j' + 1 := by omega
                  simp [hdiff]
              simpa [hbs, hprelen] using this
            rw [hnext] at hn1 hn2
            rw [hprev] at hn3
            exact ⟨hj0, by omega, by simpa [hbij] using hd, hn1, hn2, hn3⟩
        have hsuf_len_le : suf.length ≤ n := by omega
        rcases ih suf hsuf_len_le hsuf_ne hsuf_valid with ⟨ls, hls_len, hls_all, hsuf_join, _⟩
        refine ⟨pre :: ls, by simp, ?_, ?_, fun _ => by simp; omega⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact hpre_label
          · exact hls_all x hm
        · cases ls with
          | nil => simp at hls_len
          | cons l2 ls2 =>
            simp only [joinLabels]
            rw [← hsuf_join, hbs]
  have ⟨hvalid, hne⟩ := (hostLike_iff_validIdx name).mp h
  rcases hgen name.length name (Nat.le_refl _) hne hvalid with ⟨ls, hge1, hall, hjoin, _⟩
  exact ⟨ls, hge1, hall, hjoin⟩

/-- **Complete structural characterization of `host_like`**:
    `hostLike name = true` iff `name` is the `.`-join of `≥ 1` valid `HostLikeLabel`s. -/
theorem hostLike_iff_spec (name : List UInt8) :
    hostLike name = true ↔ HostLikeSpec name :=
  ⟨hostLike_to_spec, hostLike_of_spec⟩

/-!
## 8. `name_within` core, error precedence, and arbitrary-length CA path lifting
-/

theorem nameWithinDns_eq_subtrees {dns constraints : List UInt8} {reach : Reach}
    {parts : List (UInt8 × List UInt8)}
    {permitted excluded : List (List UInt8 × Bool)}
    (hparts : elements constraints = some parts)
    (hperm : subtrees parts 0xa0 0x82 = .ok permitted)
    (hexcl : subtrees parts 0xa1 0x82 = .ok excluded) :
    nameWithinDns dns constraints reach = nameWithinDnsSubtrees dns permitted excluded reach := by
  simp only [nameWithinDns, nameWithinDnsSubtrees, hparts, hperm, hexcl, bind, Except.bind]

theorem checkPermitted_allPlain (dns : List UInt8) (permitted : List (List UInt8 × Bool))
    (init : Bool) (hplain : AllPlain permitted) :
    checkPermitted dns permitted init =
      .ok (init || permitted.any (fun x => dnsWithin dns x.1)) := by
  induction permitted generalizing init with
  | nil => simp [checkPermitted]
  | cons x xs ih =>
    rcases x with ⟨b, p⟩
    have hp : p = true := hplain (b, p) (by simp)
    have hrest : AllPlain xs := fun y hy => hplain y (List.mem_cons_of_mem _ hy)
    subst hp
    simp only [checkPermitted, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih _ hrest,
               List.any_cons, Bool.or_assoc]

theorem checkPermitted_not_allPlain (dns : List UInt8) (permitted : List (List UInt8 × Bool))
    (init : Bool) (hnot : ¬ AllPlain permitted) :
    checkPermitted dns permitted init = .error .subtreeMinmax := by
  induction permitted generalizing init with
  | nil => exact absurd (fun x hx => by cases hx) hnot
  | cons x xs ih =>
    rcases x with ⟨b, p⟩
    cases p with
    | false => simp [checkPermitted]
    | true =>
      have hnot' : ¬ AllPlain xs := fun hall => hnot fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hm
        · rfl
        · exact hall y hm
      simp only [checkPermitted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih _ hnot'

theorem checkExcluded_allPlain (dns : List UInt8) (reach : Reach)
    (excluded : List (List UInt8 × Bool)) (hplain : AllPlain excluded) :
    checkExcluded dns reach excluded =
      if excluded.any (fun x => dnsWithin dns x.1 || wildcardReaches dns x.1 reach) then
        .error .excludedViolation
      else
        .ok () := by
  induction excluded with
  | nil => simp [checkExcluded]
  | cons x xs ih =>
    rcases x with ⟨b, p⟩
    have hp : p = true := hplain (b, p) (by simp)
    have hrest : AllPlain xs := fun y hy => hplain y (List.mem_cons_of_mem _ hy)
    subst hp
    simp only [checkExcluded, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_cons]
    split
    · rename_i hm; simp [hm]
    · rename_i hnm
      have hf : (dnsWithin dns b || wildcardReaches dns b reach) = false := by
        cases hval : (dnsWithin dns b || wildcardReaches dns b reach) <;> simp_all
      simp only [hf, Bool.false_or]
      exact ih hrest

theorem nameWithinDnsSubtrees_ok_iff (dns : List UInt8)
    (permitted excluded : List (List UInt8 × Bool)) (reach : Reach)
    (hp : AllPlain permitted) (he : AllPlain excluded) :
    nameWithinDnsSubtrees dns permitted excluded reach = .ok () ↔
      PermittedAllows dns permitted ∧
      ¬ ∃ x ∈ excluded, (dnsWithin dns x.1 || wildcardReaches dns x.1 reach) = true := by
  simp only [nameWithinDnsSubtrees, checkPermitted_allPlain _ _ _ hp, bind, Except.bind]
  have hperm_iff : (permitted.isEmpty || permitted.any (fun x => dnsWithin dns x.1)) = true ↔
                   PermittedAllows dns permitted := by
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, PermittedAllows]
  cases hm : (permitted.isEmpty || permitted.any (fun x => dnsWithin dns x.1)) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hpa
    exact absurd (hperm_iff.mpr hpa) (by simp [hm])
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               checkExcluded_allPlain _ _ _ he]
    have hpa : PermittedAllows dns permitted := hperm_iff.mp hm
    cases hex : excluded.any (fun x => dnsWithin dns x.1 || wildcardReaches dns x.1 reach) with
    | true =>
      simp only [↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ hno
      exact hno (List.any_eq_true.mp hex)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
      refine ⟨hpa, ?_⟩
      intro hex'
      exact absurd (List.any_eq_true.mpr hex') (by simp [hex])

/-- Error-code characterization for `nameWithinDnsSubtrees` when all subtrees are plain:
    permitted violations (47) take precedence over excluded violations (48). -/
theorem nameWithinDnsSubtrees_verdict_allPlain (dns : List UInt8)
    (permitted excluded : List (List UInt8 × Bool)) (reach : Reach)
    (hp : AllPlain permitted) (he : AllPlain excluded) :
    (nameWithinDnsSubtrees dns permitted excluded reach = .error .permittedViolation ↔
      ¬ PermittedAllows dns permitted) ∧
    (nameWithinDnsSubtrees dns permitted excluded reach = .error .excludedViolation ↔
      PermittedAllows dns permitted ∧
      ∃ x ∈ excluded, (dnsWithin dns x.1 || wildcardReaches dns x.1 reach) = true) := by
  simp only [nameWithinDnsSubtrees, checkPermitted_allPlain _ _ _ hp, bind, Except.bind]
  have hperm_iff : (permitted.isEmpty || permitted.any (fun x => dnsWithin dns x.1)) = true ↔
                   PermittedAllows dns permitted := by
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, PermittedAllows]
  cases hm : (permitted.isEmpty || permitted.any (fun x => dnsWithin dns x.1)) with
  | false =>
    have hnotp : ¬ PermittedAllows dns permitted := fun h => by
      have := hperm_iff.mpr h; simp [hm] at this
    simp [hnotp]
  | true =>
    have hpa : PermittedAllows dns permitted := hperm_iff.mp hm
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               checkExcluded_allPlain _ _ _ he]
    cases hex : excluded.any (fun x => dnsWithin dns x.1 || wildcardReaches dns x.1 reach) with
    | true =>
      have hex' : ∃ x ∈ excluded, (dnsWithin dns x.1 || wildcardReaches dns x.1 reach) = true :=
        List.any_eq_true.mp hex
      refine ⟨⟨(fun h => by cases h), (fun h => absurd hpa h)⟩,
              ⟨(fun _ => ⟨hpa, hex'⟩), (fun _ => by simp)⟩⟩
    | false =>
      have hnotex : ¬ ∃ x ∈ excluded, (dnsWithin dns x.1 || wildcardReaches dns x.1 reach) = true :=
        fun h => by have := List.any_eq_true.mpr h; simp [hex] at this
      refine ⟨⟨(fun h => by cases h), (fun h => absurd hpa h)⟩,
              ⟨(fun h => by cases h), (fun h => absurd h.2 hnotex)⟩⟩

/-- For a non-wildcard DNS name (e.g. any `hostLike` name), `wildcardReaches` is always `false`,
    so `nameWithinDnsSubtrees` agrees identically with `SubtreesAllow`. -/
theorem wildcardReaches_eq_false_of_hostLike {dns base : List UInt8} {reach : Reach}
    (h : hostLike dns = true) : wildcardReaches dns base reach = false := by
  cases hsw : stripWildcardPrefix dns with
  | none => simp [wildcardReaches, hsw]
  | some parent =>
    exfalso
    cases dns with
    | nil => simp [stripWildcardPrefix] at hsw
    | cons a xs =>
      cases xs with
      | nil => simp [stripWildcardPrefix] at hsw
      | cons b rest =>
        simp only [stripWildcardPrefix] at hsw
        split at hsw
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hv0 := ((hostLike_iff_validIdx (a :: b :: rest)).mp h).1 0 (by simp)
          have ha0 : (a :: b :: rest)[0] = starByte := hcond.1
          rcases hv0 with (ha | hu) | ⟨h0, _⟩ | ⟨h0, _⟩
          · exact isAsciiAlphanumeric_ne_star ha ha0
          · rw [ha0] at hu; revert hu; decide
          · omega
          · omega
        · contradiction

theorem nameWithinDnsSubtrees_concrete_ok_iff {dns : List UInt8}
    {permitted excluded : List (List UInt8 × Bool)} {reach : Reach}
    (hnoWc : stripWildcardPrefix dns = none) (hp : AllPlain permitted) (he : AllPlain excluded) :
    nameWithinDnsSubtrees dns permitted excluded reach = .ok () ↔
      SubtreesAllow dns permitted excluded := by
  rw [nameWithinDnsSubtrees_ok_iff dns permitted excluded reach hp he]
  have hwr : ∀ b, wildcardReaches dns b reach = false := fun b => by
    simp [wildcardReaches, hnoWc]
  simp [SubtreesAllow, ExcludedBlocks, hwr]

/-- **Main Single-Certificate Wildcard Equivalence (`Reach.names`, over `RawLabel`)**:
    Assuming plain subtrees and no literal `*.parent` in `permitted`, `name_within` accepts
    `*.parent` iff EVERY raw single-label substitution `L.parent` is permitted and not excluded. -/
theorem nameWithinDnsSubtrees_wildcard_ok_iff_forall_raw
    {parent : List UInt8} {permitted excluded : List (List UInt8 × Bool)}
    (hp : AllPlain permitted) (he : AllPlain excluded)
    (hnoWc : ∀ x ∈ permitted, ¬ EqIc x.1 (wildcardOf parent)) :
    nameWithinDnsSubtrees (wildcardOf parent) permitted excluded .names = .ok () ↔
      ∀ L, RawLabel L → SubtreesAllow (expandWildcard L parent) permitted excluded := by
  rw [nameWithinDnsSubtrees_ok_iff _ _ _ _ hp he]
  rw [permittedAllows_wildcard_iff_forall_raw hnoWc]
  have hex_iff :
      (¬ ∃ x ∈ excluded, (dnsWithin (wildcardOf parent) x.1 ||
        wildcardReaches (wildcardOf parent) x.1 .names) = true) ↔
      (∀ L, RawLabel L → ¬ ExcludedBlocks (expandWildcard L parent) excluded) := by
    constructor
    · intro hno L hL ⟨x, hx, hmatch⟩
      exact hno ⟨x, hx, (excluded_wildcard_names_iff_exists_raw parent x.1).mpr ⟨L, hL, hmatch⟩⟩
    · intro hall ⟨x, hx, hmatch⟩
      rcases (excluded_wildcard_names_iff_exists_raw parent x.1).mp hmatch with ⟨L, hL, hm⟩
      exact hall L hL ⟨x, hx, hm⟩
  rw [hex_iff]
  constructor
  · rintro ⟨h1, h2⟩ L hL
    exact ⟨h1 L hL, h2 L hL⟩
  · intro hall
    exact ⟨fun L hL => (hall L hL).1, fun L hL => (hall L hL).2⟩

/-- **Main Single-Certificate Wildcard Security Soundness (`HostLikeLabel`)**:
    If `name_within` accepts `*.parent` (with `hostLike parent = true`), then for EVERY
    `HostLikeLabel L`, the concrete hostname `L.parent` is `host_like` AND passes `name_within`. -/
theorem nameWithinDnsSubtrees_wildcard_sound_hostLike
    {parent : List UInt8} {permitted excluded : List (List UInt8 × Bool)}
    (hparent : hostLike parent = true)
    (hp : AllPlain permitted) (he : AllPlain excluded)
    (hnoWc : ∀ x ∈ permitted, ¬ EqIc x.1 (wildcardOf parent))
    (hok : nameWithinDnsSubtrees (wildcardOf parent) permitted excluded .names = .ok ()) :
    ∀ L, HostLikeLabel L →
      hostLike (expandWildcard L parent) = true ∧
      nameWithinDnsSubtrees (expandWildcard L parent) permitted excluded .names = .ok () := by
  have hall := (nameWithinDnsSubtrees_wildcard_ok_iff_forall_raw hp he hnoWc).mp hok
  intro L hL
  have hhl : hostLike (expandWildcard L parent) = true := hostLike_expandWildcard hL hparent
  refine ⟨hhl, ?_⟩
  have hnoWcExp : stripWildcardPrefix (expandWildcard L parent) = none := by
    cases hsw : stripWildcardPrefix (expandWildcard L parent) with
    | none => rfl
    | some _ =>
      exfalso
      cases hLe : L with
      | nil => exact absurd hLe hL.1
      | cons c0 cs =>
        cases cs with
        | nil =>
          simp only [expandWildcard, hLe, List.cons_append, List.nil_append, stripWildcardPrefix] at hsw
          split at hsw
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact (hostLikeLabel_to_concrete hL).2.2 (by simp [hLe, hcond.1])
          · contradiction
        | cons c1 cs' =>
          simp only [expandWildcard, hLe, List.cons_append, stripWildcardPrefix] at hsw
          split at hsw
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact (hostLikeLabel_to_concrete hL).2.2 (by simp [hLe, hcond.1])
          · contradiction
  exact (nameWithinDnsSubtrees_concrete_ok_iff hnoWcExp hp he).mpr (hall L (hostLikeLabel_to_raw hL))

/-- **Arbitrary-Length CA Path Lifting (`Reach.names`, over `RawLabel`)**:
    `*.parent` passes every certificate's name constraints on an arbitrary-length CA path iff
    EVERY raw single-label expansion `L.parent` passes every certificate on that path. -/
theorem pathWithinDnsSubtrees_wildcard_ok_iff_forall_raw
    {parent : List UInt8}
    {path : List (List (List UInt8 × Bool) × List (List UInt8 × Bool))}
    (hplain : ∀ c ∈ path, AllPlain c.1 ∧ AllPlain c.2)
    (hnoWc : ∀ c ∈ path, ∀ x ∈ c.1, ¬ EqIc x.1 (wildcardOf parent)) :
    pathWithinDnsSubtrees (wildcardOf parent) path .names = .ok () ↔
      ∀ L, RawLabel L → PathAllows (expandWildcard L parent) path := by
  induction path with
  | nil =>
    simp [pathWithinDnsSubtrees, PathAllows]
  | cons c rest ih =>
    rcases c with ⟨perm, excl⟩
    have hc_plain := hplain (perm, excl) (by simp)
    have hrest_plain : ∀ c ∈ rest, AllPlain c.1 ∧ AllPlain c.2 :=
      fun c hc => hplain c (List.mem_cons_of_mem _ hc)
    have hc_noWc : ∀ x ∈ perm, ¬ EqIc x.1 (wildcardOf parent) :=
      hnoWc (perm, excl) (by simp)
    have hrest_noWc : ∀ c ∈ rest, ∀ x ∈ c.1, ¬ EqIc x.1 (wildcardOf parent) :=
      fun c hc => hnoWc c (List.mem_cons_of_mem _ hc)
    simp only [pathWithinDnsSubtrees, bind, Except.bind]
    constructor
    · intro h L hL c hc
      cases h1 : nameWithinDnsSubtrees (wildcardOf parent) perm excl .names with
      | error e => simp [h1] at h
      | ok u =>
        simp only [h1] at h
        rcases List.mem_cons.mp hc with rfl | hm
        · exact (nameWithinDnsSubtrees_wildcard_ok_iff_forall_raw hc_plain.1 hc_plain.2 hc_noWc).mp h1 L hL
        · exact (ih hrest_plain hrest_noWc).mp h L hL c hm
    · intro hall
      have h1 : nameWithinDnsSubtrees (wildcardOf parent) perm excl .names = .ok () :=
        (nameWithinDnsSubtrees_wildcard_ok_iff_forall_raw hc_plain.1 hc_plain.2 hc_noWc).mpr
          fun L hL => hall L hL (perm, excl) (by simp)
      have h2 : pathWithinDnsSubtrees (wildcardOf parent) rest .names = .ok () :=
        (ih hrest_plain hrest_noWc).mpr fun L hL c hc => hall L hL c (List.mem_cons_of_mem _ hc)
      simp [h1, h2]

/-- **End-to-End CA Path Soundness for Wildcard Common Names (`HostLikeLabel`)**:
    if a `*.parent` common name (with `hostLike parent = true`) passes every certificate on an
    arbitrary-length path, then EVERY `HostLikeLabel` expansion `L.parent` is `host_like` and
    passes every certificate on the path. -/
theorem pathWithinDnsSubtrees_wildcard_sound_hostLike
    {parent : List UInt8}
    {path : List (List (List UInt8 × Bool) × List (List UInt8 × Bool))}
    (hparent : hostLike parent = true)
    (hplain : ∀ c ∈ path, AllPlain c.1 ∧ AllPlain c.2)
    (hnoWc : ∀ c ∈ path, ∀ x ∈ c.1, ¬ EqIc x.1 (wildcardOf parent))
    (hok : pathWithinDnsSubtrees (wildcardOf parent) path .names = .ok ()) :
    ∀ L, HostLikeLabel L →
      hostLike (expandWildcard L parent) = true ∧
      pathWithinDnsSubtrees (expandWildcard L parent) path .names = .ok () := by
  intro L hL
  refine ⟨hostLike_expandWildcard hL hparent, ?_⟩
  induction path with
  | nil => simp [pathWithinDnsSubtrees]
  | cons c rest ih =>
    rcases c with ⟨perm, excl⟩
    have hc_plain := hplain (perm, excl) (by simp)
    have hc_noWc := hnoWc (perm, excl) (by simp)
    simp only [pathWithinDnsSubtrees, bind, Except.bind] at hok ⊢
    cases h1 : nameWithinDnsSubtrees (wildcardOf parent) perm excl .names with
    | error e => simp [h1] at hok
    | ok u =>
      simp only [h1] at hok
      have h1' := (nameWithinDnsSubtrees_wildcard_sound_hostLike hparent hc_plain.1 hc_plain.2 hc_noWc h1 L hL).2
      have h2' := ih (fun c hc => hplain c (List.mem_cons_of_mem _ hc))
                     (fun c hc => hnoWc c (List.mem_cons_of_mem _ hc)) hok
      rw [h1']
      exact h2'

end Constraints
