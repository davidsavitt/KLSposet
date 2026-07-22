import KLSposet.Characters

set_option autoImplicit false

namespace KLSposet

/-- The set `Z_ss(sigma)` of ordered character pairs obtained from all profiles. -/
noncomputable def semisimpleCharacterSet {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (sigma : PhantomWeight p f) :
    Set (OrderedCharacterPair I A) :=
  Set.range (profileCharacterPair hp hf chars sigma)

/-- The collection `Z_ss` of all semisimple character sets attached to
phantom weights. -/
noncomputable def semisimpleCharacterSetFamily {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    Set (Set (OrderedCharacterPair I A)) :=
  Set.range (semisimpleCharacterSet hp hf chars)

/-- Membership in `Z_ss(sigma)` is equivalent to having a profile witness. -/
theorem mem_semisimpleCharacterSet_iff {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) (sigma : PhantomWeight p f)
    (rho : OrderedCharacterPair I A) :
    rho ∈ semisimpleCharacterSet hp hf chars sigma ↔
      ∃ J : Profile f, profileCharacterPair hp hf chars sigma J = rho := by
  rfl

/-- An inclusion is simple inside a specified family of sets when it is
proper and has no member of the family strictly between its endpoints. -/
def SimpleInclusionIn {alpha : Type*} (family : Set (Set alpha))
    (X Y : Set alpha) : Prop :=
  X ⊂ Y ∧ ∀ Z ∈ family, ¬(X ⊂ Z ∧ Z ⊂ Y)

end KLSposet
