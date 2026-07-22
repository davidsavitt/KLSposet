import KLSposet.FinalSimplicity
import KLSposet.SteinbergToBarsottiTate

set_option autoImplicit false

namespace KLSposet

namespace PBoundedHodgeType

/-- The manuscript's equivalence relation on bounded Hodge types, after
translation by `Λ` has been absorbed by the exact phantom encoding. -/
def Equivalent {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (r s : PBoundedHodgeType p f) : Prop :=
  PhantomWeight.Equivalent hp hf
    (PhantomWeight.ofHodge hf r) (PhantomWeight.ofHodge hf s)

/-- The exceptional local coordinate pattern in part (iii), expressed on a
bounded Hodge type through its exact phantom coordinates. -/
def ExceptionalForSimplicity {p f : Nat} (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f) : Prop :=
  (PhantomWeight.ofHodge hf r).ExceptionalForSimplicity j

end PBoundedHodgeType

/-- The semisimple support set attached to a bounded Hodge type. -/
noncomputable def hodgeSemisimpleCharacterSet
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (r : PBoundedHodgeType p f) : Set (OrderedCharacterPair I A) :=
  semisimpleCharacterSet hp hf chars (PhantomWeight.ofHodge hf r)

/-- The family `rZss` presented by bounded Hodge types. -/
noncomputable def hodgeSemisimpleCharacterSetFamily
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    Set (Set (OrderedCharacterPair I A)) :=
  Set.range (hodgeSemisimpleCharacterSet hp hf chars)

/-- Presenting semisimple supports by bounded Hodge types or by phantom
weights gives exactly the same finite family. -/
theorem hodgeSemisimpleCharacterSetFamily_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    hodgeSemisimpleCharacterSetFamily hp hf chars =
      semisimpleCharacterSetFamily hp hf chars := by
  ext X
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨PhantomWeight.ofHodge hf r, rfl⟩
  · rintro ⟨sigma, rfl⟩
    refine ⟨sigma.toHodge, ?_⟩
    simp [hodgeSemisimpleCharacterSet,
      PhantomWeight.ofHodge_toHodge hp hf]

/-- Part (i) of `thm:Zss` for bounded Hodge types. The exceptional pair is
equivalent to Barsotti--Tate and Steinberg representatives with one common
translation exponent `t`. -/
-- KLSposet.hodgeSemisimpleCharacterSet_eq_iff_equivalent_or_barsottiTate_steinberg formalizes \label{thm:Zss} in poset.tex.
theorem hodgeSemisimpleCharacterSet_eq_iff_equivalent_or_barsottiTate_steinberg
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (r s : PBoundedHodgeType p f) :
    hodgeSemisimpleCharacterSet (by omega) hf chars r =
        hodgeSemisimpleCharacterSet (by omega) hf chars s ↔
      r.Equivalent (by omega) hf s ∨
        ∃ t : ZMod (p ^ f - 1),
          (r.Equivalent (by omega) hf
                (PhantomWeight.barsottiTate p f (by omega) t).toHodge ∧
              s.Equivalent (by omega) hf
                (PhantomWeight.steinberg p f t).toHodge) ∨
            (r.Equivalent (by omega) hf
                (PhantomWeight.steinberg p f t).toHodge ∧
              s.Equivalent (by omega) hf
                (PhantomWeight.barsottiTate p f (by omega) t).toHodge) := by
  rw [hodgeSemisimpleCharacterSet, hodgeSemisimpleCharacterSet]
  constructor
  · intro hEq
    rcases (semisimpleCharacterSet_eq_iff_equivalent_or_barsottiTate_steinberg
        hp3 hpOdd hf chars (PhantomWeight.ofHodge hf r)
          (PhantomWeight.ofHodge hf s)).mp hEq with
      hEquivalent | ⟨t, hForward | hReverse⟩
    · exact Or.inl hEquivalent
    · right
      refine ⟨t, Or.inl ⟨?_, ?_⟩⟩
      · unfold PBoundedHodgeType.Equivalent
        rw [PhantomWeight.ofHodge_toHodge (by omega) hf, hForward.1]
        exact Relation.EqvGen.refl _
      · unfold PBoundedHodgeType.Equivalent
        rw [PhantomWeight.ofHodge_toHodge (by omega) hf, hForward.2]
        exact Relation.EqvGen.refl _
    · right
      refine ⟨t, Or.inr ⟨?_, ?_⟩⟩
      · unfold PBoundedHodgeType.Equivalent
        rw [PhantomWeight.ofHodge_toHodge (by omega) hf, hReverse.1]
        exact Relation.EqvGen.refl _
      · unfold PBoundedHodgeType.Equivalent
        rw [PhantomWeight.ofHodge_toHodge (by omega) hf, hReverse.2]
        exact Relation.EqvGen.refl _
  · rintro (hEquivalent | ⟨t, hForward | hReverse⟩)
    · exact semisimpleCharacterSet_eq_of_equivalent (by omega) hf chars
        hEquivalent
    · calc
        semisimpleCharacterSet (by omega) hf chars
            (PhantomWeight.ofHodge hf r) =
            semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.ofHodge hf
                (PhantomWeight.barsottiTate p f (by omega) t).toHodge) :=
          semisimpleCharacterSet_eq_of_equivalent (by omega) hf chars
            hForward.1
        _ = semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.barsottiTate p f (by omega) t) := by
          rw [PhantomWeight.ofHodge_toHodge (by omega) hf]
        _ = semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.steinberg p f t) :=
          barsottiTate_semisimpleCharacterSet_eq_steinberg
            (by omega) hf chars t
        _ = semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.ofHodge hf
                (PhantomWeight.steinberg p f t).toHodge) := by
          rw [PhantomWeight.ofHodge_toHodge (by omega) hf]
        _ = semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.ofHodge hf s) :=
          (semisimpleCharacterSet_eq_of_equivalent (by omega) hf chars
            hForward.2).symm
    · calc
        semisimpleCharacterSet (by omega) hf chars
            (PhantomWeight.ofHodge hf r) =
            semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.ofHodge hf
                (PhantomWeight.steinberg p f t).toHodge) :=
          semisimpleCharacterSet_eq_of_equivalent (by omega) hf chars
            hReverse.1
        _ = semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.steinberg p f t) := by
          rw [PhantomWeight.ofHodge_toHodge (by omega) hf]
        _ = semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.barsottiTate p f (by omega) t) :=
          (barsottiTate_semisimpleCharacterSet_eq_steinberg
            (by omega) hf chars t).symm
        _ = semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.ofHodge hf
                (PhantomWeight.barsottiTate p f (by omega) t).toHodge) := by
          rw [PhantomWeight.ofHodge_toHodge (by omega) hf]
        _ = semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.ofHodge hf s) :=
          (semisimpleCharacterSet_eq_of_equivalent (by omega) hf chars
            hReverse.2).symm

/-- The alternatives in part (ii) of `thm:Zss`, now retaining an actual
bounded Hodge type and an actual valid Hodge operation. -/
-- KLSposet.HodgeSimpleSupportInclusionClassification formalizes \label{thm:Zss} in poset.tex.
inductive HodgeSimpleSupportInclusionClassification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (X Y : Set (OrderedCharacterPair I A)) : Prop where
  | mu (r : PBoundedHodgeType p f) (j : ZMod f)
      (valid : r.MuValid j)
      (hSource : X = hodgeSemisimpleCharacterSet hp hf chars r)
      (hTarget : Y = hodgeSemisimpleCharacterSet hp hf chars
        (r.mu hf j valid))
  | theta (r : PBoundedHodgeType p f) (j : ZMod f)
      (valid : r.ThetaValid j)
      (hSource : X = hodgeSemisimpleCharacterSet hp hf chars r)
      (hTarget : Y = hodgeSemisimpleCharacterSet hp hf chars
        (r.theta hf j valid))
  | nu (r : PBoundedHodgeType p f) (j : ZMod f)
      (valid : r.NuValid j)
      (hSource : X = hodgeSemisimpleCharacterSet hp hf chars r)
      (hTarget : Y = hodgeSemisimpleCharacterSet hp hf chars
        (r.nu (by omega) hf j valid))
  | unramifiedCritical (t : ZMod (p ^ f - 1))
      (hSource : X = hodgeSemisimpleCharacterSet hp hf chars
        (PhantomWeight.unramified p f t).toHodge)
      (hTarget : Y = hodgeSemisimpleCharacterSet hp hf chars
        (PhantomWeight.critical p f t).toHodge)

/-- Part (ii) of `thm:Zss`: every simple inclusion in the Hodge-presented
support family is one valid Hodge operation or the unramified-to-critical
inclusion with one common translation exponent. -/
-- KLSposet.hodgeSimpleSupportInclusion_classification formalizes \label{thm:Zss} in poset.tex.
theorem hodgeSimpleSupportInclusion_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (X Y : Set (OrderedCharacterPair I A))
    (hX : X ∈ hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
    (hY : Y ∈ hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
    (hSimple : SimpleInclusionIn
      (hodgeSemisimpleCharacterSetFamily (by omega) hf chars) X Y) :
    HodgeSimpleSupportInclusionClassification (by omega) hf chars X Y := by
  have hFamily := hodgeSemisimpleCharacterSetFamily_eq (by omega) hf chars
  have hX' : X ∈ semisimpleCharacterSetFamily (by omega) hf chars := by
    rw [← hFamily]
    exact hX
  have hY' : Y ∈ semisimpleCharacterSetFamily (by omega) hf chars := by
    rw [← hFamily]
    exact hY
  have hSimple' : SimpleInclusionIn
      (semisimpleCharacterSetFamily (by omega) hf chars) X Y := by
    rw [← hFamily]
    exact hSimple
  have hClassification := simpleSupportInclusion_classification hp3 hpOdd hf
    chars X Y hX' hY' hSimple'
  cases hClassification with
  | mu sigma j valid hSource hTarget =>
      let r : PBoundedHodgeType p f := sigma.toHodge
      have hEncode : PhantomWeight.ofHodge hf r = sigma :=
        PhantomWeight.ofHodge_toHodge (by omega) hf sigma
      have validR : r.MuValid j :=
        (PhantomWeight.muValid_iff_ofHodge hf r j).mpr (by
          simpa only [hEncode] using valid)
      exact .mu r j validR
        (by simpa only [hodgeSemisimpleCharacterSet, hEncode] using hSource)
        (by simpa only [hodgeSemisimpleCharacterSet,
          PhantomWeight.ofHodge_mu, hEncode] using hTarget)
  | theta sigma j valid hSource hTarget =>
      let r : PBoundedHodgeType p f := sigma.toHodge
      have hEncode : PhantomWeight.ofHodge hf r = sigma :=
        PhantomWeight.ofHodge_toHodge (by omega) hf sigma
      have validR : r.ThetaValid j :=
        (PhantomWeight.thetaValid_iff_ofHodge hf r j).mpr (by
          simpa only [hEncode] using valid)
      exact .theta r j validR
        (by simpa only [hodgeSemisimpleCharacterSet, hEncode] using hSource)
        (by simpa only [hodgeSemisimpleCharacterSet,
          PhantomWeight.ofHodge_theta, hEncode] using hTarget)
  | nu sigma j valid hSource hTarget =>
      let r : PBoundedHodgeType p f := sigma.toHodge
      have hEncode : PhantomWeight.ofHodge hf r = sigma :=
        PhantomWeight.ofHodge_toHodge (by omega) hf sigma
      have validR : r.NuValid j :=
        (PhantomWeight.nuValid_iff_ofHodge hf r j).mpr (by
          simpa only [hEncode] using valid)
      exact .nu r j validR
        (by simpa only [hodgeSemisimpleCharacterSet, hEncode] using hSource)
        (by simpa only [hodgeSemisimpleCharacterSet,
          PhantomWeight.ofHodge_nu, hEncode] using hTarget)
  | unramifiedCritical t hSource hTarget =>
      exact .unramifiedCritical t
        (by
          rw [hodgeSemisimpleCharacterSet,
            PhantomWeight.ofHodge_toHodge (by omega) hf]
          exact hSource)
        (by
          rw [hodgeSemisimpleCharacterSet,
            PhantomWeight.ofHodge_toHodge (by omega) hf]
          exact hTarget)

/-- The exceptional unramified-to-critical inclusion in part (ii) is simple
in the Hodge-presented family. -/
-- KLSposet.hodgeUnramifiedCritical_simpleInclusion formalizes \label{thm:Zss} in poset.tex.
theorem hodgeUnramifiedCritical_simpleInclusion
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) :
    SimpleInclusionIn
      (hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
      (hodgeSemisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.unramified p f t).toHodge)
      (hodgeSemisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f t).toHodge) := by
  rw [hodgeSemisimpleCharacterSetFamily_eq (by omega) hf chars]
  rw [hodgeSemisimpleCharacterSet, hodgeSemisimpleCharacterSet,
    PhantomWeight.ofHodge_toHodge (by omega) hf,
    PhantomWeight.ofHodge_toHodge (by omega) hf]
  exact unramified_critical_semisimpleCharacterSet_simple hp3 hf chars t

namespace PBoundedHodgeType

/-- A valid Hodge `mu_j` operation gives a simple support inclusion exactly
when it is non-invertible. -/
-- KLSposet.PBoundedHodgeType.mu_simpleInclusion_iff formalizes \label{thm:Zss} in poset.tex.
theorem mu_simpleInclusion_iff
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (r : PBoundedHodgeType p f) (j : ZMod f) (valid : r.MuValid j) :
    SimpleInclusionIn
        (hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
        (hodgeSemisimpleCharacterSet (by omega) hf chars r)
        (hodgeSemisimpleCharacterSet (by omega) hf chars
          (r.mu hf j valid)) ↔
      (PhantomWeight.ofHodge hf r).u j ≠ 1 := by
  rw [hodgeSemisimpleCharacterSetFamily_eq (by omega) hf chars]
  rw [hodgeSemisimpleCharacterSet, hodgeSemisimpleCharacterSet,
    PhantomWeight.ofHodge_mu]
  exact PhantomWeight.mu_simpleInclusion_iff hp3 hpOdd hf chars
    (PhantomWeight.ofHodge hf r) j
      ((PhantomWeight.muValid_iff_ofHodge hf r j).mp valid)

/-- A valid Hodge `theta_j` operation gives a simple support inclusion
exactly outside the manuscript's exceptional coordinate pattern. -/
-- KLSposet.PBoundedHodgeType.theta_simpleInclusion_iff formalizes \label{thm:Zss} in poset.tex.
theorem theta_simpleInclusion_iff
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (r : PBoundedHodgeType p f) (j : ZMod f)
    (valid : r.ThetaValid j) :
    SimpleInclusionIn
        (hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
        (hodgeSemisimpleCharacterSet (by omega) hf chars r)
        (hodgeSemisimpleCharacterSet (by omega) hf chars
          (r.theta hf j valid)) ↔
      ¬ r.ExceptionalForSimplicity hf j := by
  rw [hodgeSemisimpleCharacterSetFamily_eq (by omega) hf chars]
  rw [hodgeSemisimpleCharacterSet, hodgeSemisimpleCharacterSet,
    PhantomWeight.ofHodge_theta]
  exact PhantomWeight.theta_simpleInclusion_iff hp3 hpOdd hf chars
    (PhantomWeight.ofHodge hf r) j
      ((PhantomWeight.thetaValid_iff_ofHodge hf r j).mp valid)

/-- A valid Hodge `nu_j` operation gives a simple support inclusion exactly
when it is non-invertible and outside the exceptional coordinate pattern. -/
-- KLSposet.PBoundedHodgeType.nu_simpleInclusion_iff formalizes \label{thm:Zss} in poset.tex.
theorem nu_simpleInclusion_iff
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (r : PBoundedHodgeType p f) (j : ZMod f) (valid : r.NuValid j) :
    SimpleInclusionIn
        (hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
        (hodgeSemisimpleCharacterSet (by omega) hf chars r)
        (hodgeSemisimpleCharacterSet (by omega) hf chars
          (r.nu (by omega) hf j valid)) ↔
      (PhantomWeight.ofHodge hf r).u (j + 1) ≠ p ∧
        ¬ r.ExceptionalForSimplicity hf j := by
  rw [hodgeSemisimpleCharacterSetFamily_eq (by omega) hf chars]
  rw [hodgeSemisimpleCharacterSet, hodgeSemisimpleCharacterSet,
    PhantomWeight.ofHodge_nu]
  exact PhantomWeight.nu_simpleInclusion_iff hp3 hpOdd hf chars
    (PhantomWeight.ofHodge hf r) j
      ((PhantomWeight.nuValid_iff_ofHodge hf r j).mp valid)

end PBoundedHodgeType

/-- The three conclusions of `thm:Zss`, packaged at the level of bounded
Hodge types and their semisimple support sets. The final four fields state
part (iii) for every kind of inclusion appearing in part (ii). -/
-- KLSposet.HodgeSemisimpleSupportConclusions formalizes \label{thm:Zss} in poset.tex.
structure HodgeSemisimpleSupportConclusions
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) : Prop where
  equalityClassification : ∀ r s : PBoundedHodgeType p f,
    hodgeSemisimpleCharacterSet (by omega) hf chars r =
        hodgeSemisimpleCharacterSet (by omega) hf chars s ↔
      r.Equivalent (by omega) hf s ∨
        ∃ t : ZMod (p ^ f - 1),
          (r.Equivalent (by omega) hf
                (PhantomWeight.barsottiTate p f (by omega) t).toHodge ∧
              s.Equivalent (by omega) hf
                (PhantomWeight.steinberg p f t).toHodge) ∨
            (r.Equivalent (by omega) hf
                (PhantomWeight.steinberg p f t).toHodge ∧
              s.Equivalent (by omega) hf
                (PhantomWeight.barsottiTate p f (by omega) t).toHodge)
  simpleInclusionClassification : ∀ X Y : Set (OrderedCharacterPair I A),
    X ∈ hodgeSemisimpleCharacterSetFamily (by omega) hf chars →
    Y ∈ hodgeSemisimpleCharacterSetFamily (by omega) hf chars →
    SimpleInclusionIn
        (hodgeSemisimpleCharacterSetFamily (by omega) hf chars) X Y →
      HodgeSimpleSupportInclusionClassification (by omega) hf chars X Y
  unramifiedCriticalSimple : ∀ t : ZMod (p ^ f - 1),
    SimpleInclusionIn
      (hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
      (hodgeSemisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.unramified p f t).toHodge)
      (hodgeSemisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f t).toHodge)
  muSimplicity : ∀ (r : PBoundedHodgeType p f) (j : ZMod f)
      (valid : r.MuValid j),
    SimpleInclusionIn
        (hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
        (hodgeSemisimpleCharacterSet (by omega) hf chars r)
        (hodgeSemisimpleCharacterSet (by omega) hf chars
          (r.mu hf j valid)) ↔
      (PhantomWeight.ofHodge hf r).u j ≠ 1
  thetaSimplicity : ∀ (r : PBoundedHodgeType p f) (j : ZMod f)
      (valid : r.ThetaValid j),
    SimpleInclusionIn
        (hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
        (hodgeSemisimpleCharacterSet (by omega) hf chars r)
        (hodgeSemisimpleCharacterSet (by omega) hf chars
          (r.theta hf j valid)) ↔
      ¬ r.ExceptionalForSimplicity hf j
  nuSimplicity : ∀ (r : PBoundedHodgeType p f) (j : ZMod f)
      (valid : r.NuValid j),
    SimpleInclusionIn
        (hodgeSemisimpleCharacterSetFamily (by omega) hf chars)
        (hodgeSemisimpleCharacterSet (by omega) hf chars r)
        (hodgeSemisimpleCharacterSet (by omega) hf chars
          (r.nu (by omega) hf j valid)) ↔
      (PhantomWeight.ofHodge hf r).u (j + 1) ≠ p ∧
        ¬ r.ExceptionalForSimplicity hf j

/-- The complete bounded-Hodge-type form of `thm:Zss`. -/
-- KLSposet.hodgeSemisimpleSupport_theorem formalizes \label{thm:Zss} in poset.tex.
theorem hodgeSemisimpleSupport_theorem
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    HodgeSemisimpleSupportConclusions hp3 hpOdd hf chars where
  equalityClassification :=
    hodgeSemisimpleCharacterSet_eq_iff_equivalent_or_barsottiTate_steinberg
      hp3 hpOdd hf chars
  simpleInclusionClassification :=
    hodgeSimpleSupportInclusion_classification hp3 hpOdd hf chars
  unramifiedCriticalSimple :=
    hodgeUnramifiedCritical_simpleInclusion hp3 hf chars
  muSimplicity := PBoundedHodgeType.mu_simpleInclusion_iff
    hp3 hpOdd hf chars
  thetaSimplicity := PBoundedHodgeType.theta_simpleInclusion_iff
    hp3 hpOdd hf chars
  nuSimplicity := PBoundedHodgeType.nu_simpleInclusion_iff
    hp3 hpOdd hf chars

/-- Universe-zero audit alias for the complete bounded-Hodge-type form of
`thm:Zss`. The theorem above remains universe-polymorphic. -/
-- KLSposet.hodgeSemisimpleSupport_theorem_type0 formalizes \label{thm:Zss} in poset.tex.
theorem hodgeSemisimpleSupport_theorem_type0
    {p f : Nat} {I A : Type 0} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    HodgeSemisimpleSupportConclusions hp3 hpOdd hf chars :=
  hodgeSemisimpleSupport_theorem hp3 hpOdd hf chars

end KLSposet
