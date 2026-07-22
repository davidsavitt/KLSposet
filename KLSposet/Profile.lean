import KLSposet.PhantomWeight

set_option autoImplicit false

namespace KLSposet

/-- A profile is either an arbitrary subset of `ZMod f`, or a subset of
`ZMod (2 * f)` containing exactly one element from each pair `{i, i + f}`. -/
-- KLSposet.Profile formalizes \label{def:profile} in poset.tex.
inductive Profile (f : Nat) where
  | niveauOne (carrier : Set (ZMod f))
  | niveauTwo (carrier : Set (ZMod (2 * f)))
      (complementary : ∀ i, i ∈ carrier ↔ i + f ∉ carrier)

namespace Profile

/-- The two possible niveaux of a profile. -/
-- KLSposet.Profile.Niveau formalizes \label{def:profile} in poset.tex.
inductive Niveau where
  | one
  | two
deriving DecidableEq

/-- The niveau of a profile. -/
-- KLSposet.Profile.niveau formalizes \label{def:profile} in poset.tex.
def niveau {f : Nat} : Profile f → Niveau
  | .niveauOne _ => .one
  | .niveauTwo _ _ => .two

/-- The cyclic index type on which a profile is defined. -/
def Index {f : Nat} : Profile f → Type
  | .niveauOne _ => ZMod f
  | .niveauTwo _ _ => ZMod (2 * f)

/-- The underlying subset of a profile, viewed on its niveau-dependent index type. -/
def set {f : Nat} : (J : Profile f) → Set J.Index
  | .niveauOne carrier => carrier
  | .niveauTwo carrier _ => carrier

/-- Membership in a profile. -/
def Contains {f : Nat} (J : Profile f) (i : J.Index) : Prop :=
  i ∈ J.set

/-- The complementary profile. -/
def compl {f : Nat} : Profile f → Profile f
  | .niveauOne carrier => .niveauOne carrierᶜ
  | .niveauTwo carrier complementary => .niveauTwo carrierᶜ (by
      intro i
      simpa only [Set.mem_compl_iff, not_not] using not_congr (complementary i))

/-- Taking the complement preserves the niveau. -/
@[simp]
theorem niveau_compl {f : Nat} (J : Profile f) : J.compl.niveau = J.niveau := by
  cases J <;> rfl

/-- The indicator function of a profile. -/
noncomputable def indicator {f : Nat} (J : Profile f) (i : J.Index) : Nat :=
  by
    classical
    exact if J.Contains i then 1 else 0

/-- The indicator is one exactly on the profile. -/
theorem indicator_eq_one_iff {f : Nat} (J : Profile f) (i : J.Index) :
    J.indicator i = 1 ↔ J.Contains i := by
  classical
  simp [indicator]

/-- The sign `epsilon_i^J = (-1) ^ delta_J(i)` attached to a profile. -/
noncomputable def sign {f : Nat} (J : Profile f) (i : J.Index) : Int :=
  (-1) ^ J.indicator i

/-- The profile sign is `-1` exactly on the profile. -/
theorem sign_eq_neg_one_iff {f : Nat} (J : Profile f) (i : J.Index) :
    J.sign i = -1 ↔ J.Contains i := by
  classical
  by_cases hi : J.Contains i <;> simp [sign, indicator, hi]

/-- Every profile sign has absolute value one. -/
theorem abs_sign {f : Nat} (J : Profile f) (i : J.Index) :
    |J.sign i| = 1 := by
  classical
  by_cases hi : J.Contains i <;> simp [sign, indicator, hi]

end Profile

end KLSposet
