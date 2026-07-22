import KLSposet.PhantomWeight

set_option autoImplicit false

namespace KLSposet

namespace PBoundedHodgeType

/-- The canonical bounded representative of the Barsotti--Tate Hodge type. -/
def barsottiTate {p f : Nat} (hp : 2 ≤ p) : PBoundedHodgeType p f :=
  PhantomWeight.toHodge (PhantomWeight.barsottiTate p f (by omega) 0)

/-- The canonical bounded representative of the Steinberg Hodge type. -/
def steinberg {p f : Nat} : PBoundedHodgeType p f :=
  PhantomWeight.toHodge (PhantomWeight.steinberg p f 0)

/-- A chain of `n` successive valid `nu` operations, beginning at `start` and
advancing the operation index by one at every step. -/
def NuChain {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f) (start : ZMod f) :
    Nat → PBoundedHodgeType p f → PBoundedHodgeType p f → Prop
  | 0, r, s => s = r
  | n + 1, r, s =>
      ∃ mid, NuChain hp hf start n r mid ∧
        ∃ valid : mid.NuValid (start + (n : ZMod f)),
          s = mid.nu hp hf (start + (n : ZMod f)) valid

end PBoundedHodgeType

namespace PhantomWeight

/-- A chain of `n` successive valid phantom-weight `nu` operations, with the
same cyclic indexing convention as the Hodge-level chain. -/
def NuChain {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f) (start : ZMod f) :
    Nat → PhantomWeight p f → PhantomWeight p f → Prop
  | 0, sigma, tau => tau = sigma
  | n + 1, sigma, tau =>
      ∃ mid, NuChain hp hf start n sigma mid ∧
        ∃ valid : mid.NuValid (start + (n : ZMod f)),
          tau = mid.nu hp hf (start + (n : ZMod f)) valid

/-- Every phantom `nu` chain starting at a Hodge encoding lifts to the same
chain of valid operations on bounded Hodge types. -/
theorem liftNuChain {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (start : ZMod f) (n : Nat) (r : PBoundedHodgeType p f)
    (tau : PhantomWeight p f)
    (hchain : NuChain hp hf start n (ofHodge hf r) tau) :
    ∃ s, PBoundedHodgeType.NuChain hp hf start n r s ∧ ofHodge hf s = tau := by
  induction n generalizing tau with
  | zero =>
      change tau = ofHodge hf r at hchain
      exact ⟨r, rfl, hchain.symm⟩
  | succ n ih =>
      rcases hchain with ⟨mid, hprev, valid, htau⟩
      rcases ih mid hprev with ⟨s, hs, hsEncoding⟩
      have hvalid : s.NuValid (start + (n : ZMod f)) :=
        (nuValid_iff_ofHodge hf s _).mpr (by simpa only [hsEncoding] using valid)
      let out := s.nu hp hf (start + (n : ZMod f)) hvalid
      refine ⟨out, ⟨s, hs, hvalid, rfl⟩, ?_⟩
      calc
        ofHodge hf out =
            (ofHodge hf s).nu hp hf (start + (n : ZMod f))
              ((nuValid_iff_ofHodge hf s _).mp hvalid) :=
          ofHodge_nu hp hf s _ hvalid
        _ = mid.nu hp hf (start + (n : ZMod f)) valid := by
          simp only [hsEncoding]
        _ = tau := htau.symm

/-- If one theta operation produces the canonical Steinberg weight, the
source has the unique local coordinate pattern needed by the displayed
Steinberg-to--Barsotti--Tate chain. -/
theorem sourceCoordinates_of_theta_eq_steinberg {p f : Nat} (hp : 2 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.ThetaValid j)
    (hTheta : sigma.theta hf j valid = steinberg p f 0) :
    sigma.u j = p - 1 ∧ sigma.u (j + 1) = 0 ∧
      (∀ i, i ≠ j → i ≠ j + 1 → sigma.u i = p) ∧
      sigma.t = inversePower p f hf j := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have hj := congrFun (congrArg PhantomWeight.u hTheta) j
  have hj1 := congrFun (congrArg PhantomWeight.u hTheta) (j + 1)
  have ht := congrArg PhantomWeight.t hTheta
  have huj : sigma.u j = p - 1 := by
    simp only [theta, if_pos, steinberg, constantWeight] at hj
    omega
  refine ⟨huj, valid.2, ?_, ?_⟩
  · intro i hij hij1
    have hi := congrFun (congrArg PhantomWeight.u hTheta) i
    simpa only [theta, hij, hij1, if_false, steinberg, constantWeight] using hi
  · simp only [theta, steinberg, constantWeight] at ht
    exact sub_eq_zero.mp ht

/-- The explicit intermediate phantom weight after the first `n` operations
in the cyclic `nu` chain from a theta preimage of Steinberg. -/
def steinbergToBarsottiTateState {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (j : ZMod f) (n : Nat) (_hn : n ≤ f - 1) : PhantomWeight p f where
  u i :=
    if n = f - 1 then 1
    else if (i - j).val = 0 then p - 1
    else if (i - j).val ≤ n then 1
    else if (i - j).val = n + 1 then 0
    else p
  u_le i := by
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  t := if n = f - 1 then 0 else inversePower p f hf j

/-- The initial explicit state is the unique theta preimage of the canonical
Steinberg phantom weight. -/
theorem steinbergToBarsottiTateState_zero {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f)
    (huj : sigma.u j = p - 1) (huj1 : sigma.u (j + 1) = 0)
    (hother : ∀ i, i ≠ j → i ≠ j + 1 → sigma.u i = p)
    (ht : sigma.t = inversePower p f hf j) :
    steinbergToBarsottiTateState hp hf j 0 (by omega) = sigma := by
  letI : NeZero f := ⟨by omega⟩
  letI : Fact (1 < f) := ⟨by omega⟩
  have hfsub : 0 ≠ f - 1 := by omega
  apply ext
  · funext i
    have hzero : (i - j).val = 0 ↔ i = j := by
      rw [ZMod.val_eq_zero]
      constructor
      · intro h
        apply sub_eq_zero.mp h
      · exact sub_eq_zero.mpr
    have hone : (i - j).val = 1 ↔ i = j + 1 := by
      constructor
      · intro h
        have hcast : i - j = (1 : ZMod f) := by
          rw [← ZMod.natCast_zmod_val (i - j), h]
          norm_num
        linear_combination hcast
      · intro h
        subst i
        have hdiff : j + 1 - j = (1 : ZMod f) := by ring
        rw [hdiff, ZMod.val_one]
    by_cases hij : i = j
    · subst i
      change (if 0 = f - 1 then 1 else if (j - j).val = 0 then p - 1
        else if (j - j).val ≤ 0 then 1
        else if (j - j).val = 1 then 0 else p) = sigma.u j
      rw [if_neg hfsub]
      simp [huj]
    · by_cases hij1 : i = j + 1
      · subst i
        change (if 0 = f - 1 then 1 else if (j + 1 - j).val = 0 then p - 1
          else if (j + 1 - j).val ≤ 0 then 1
          else if (j + 1 - j).val = 1 then 0 else p) = sigma.u (j + 1)
        rw [show j + 1 - j = (1 : ZMod f) by ring, ZMod.val_one,
          if_neg hfsub]
        simp [huj1]
      · have hvalPos : 0 < (i - j).val := by
          have := (hzero.not.mpr hij)
          omega
        have hvalNeOne : (i - j).val ≠ 1 := hone.not.mpr hij1
        change (if 0 = f - 1 then 1 else if (i - j).val = 0 then p - 1
          else if (i - j).val ≤ 0 then 1
          else if (i - j).val = 1 then 0 else p) = sigma.u i
        rw [if_neg hfsub, if_neg (by omega), if_neg (by omega),
          if_neg hvalNeOne]
        exact (hother i hij hij1).symm
  · change (if 0 = f - 1 then 0 else inversePower p f hf j) = sigma.t
    rw [if_neg hfsub, ht]

/-- After `f - 1` steps, the explicit state is the canonical
Barsotti--Tate phantom weight. -/
theorem steinbergToBarsottiTateState_last {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (j : ZMod f) :
    steinbergToBarsottiTateState hp hf j (f - 1) le_rfl =
      barsottiTate p f (by omega) 0 := by
  apply ext
  · funext i
    simp [steinbergToBarsottiTateState, barsottiTate, constantWeight]
  · simp [steinbergToBarsottiTateState, barsottiTate, constantWeight]

/-- One valid `nu` operation advances the explicit state by one position. -/
theorem steinbergToBarsottiTateState_succ {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (j : ZMod f) (n : Nat) (hn : n + 1 ≤ f - 1) :
    ∃ valid : (steinbergToBarsottiTateState hp hf j n (by omega)).NuValid
        (j + (n + 1 : Nat)),
      (steinbergToBarsottiTateState hp hf j n (by omega)).nu (by omega) hf
          (j + (n + 1 : Nat)) valid =
        steinbergToBarsottiTateState hp hf j (n + 1) hn := by
  letI : NeZero f := ⟨by omega⟩
  letI : Fact (1 < f) := ⟨by omega⟩
  letI : NeZero (p ^ f - 1) := ⟨by
    have : 1 < p ^ f := one_lt_pow₀ (by omega) (by omega)
    omega⟩
  let old := steinbergToBarsottiTateState hp hf j n (by omega)
  let k : ZMod f := j + (n + 1 : Nat)
  have hnlt : n < f - 1 := by omega
  have hn1lt : n + 1 < f := by omega
  have hkdiff : k - j = ((n + 1 : Nat) : ZMod f) := by
    dsimp only [k]
    push_cast
    ring
  have hkval : (k - j).val = n + 1 := by
    rw [hkdiff, ZMod.val_natCast_of_lt hn1lt]
  have hvalid : old.NuValid k := by
    change old.u k = 0
    change (if n = f - 1 then 1 else if (k - j).val = 0 then p - 1
      else if (k - j).val ≤ n then 1
      else if (k - j).val = n + 1 then 0 else p) = 0
    rw [if_neg (by omega), hkval]
    simp
  refine ⟨hvalid, ?_⟩
  apply ext
  · funext i
    by_cases hik : i = k
    · subst i
      change (old.nu (by omega) hf k hvalid).u k =
        (steinbergToBarsottiTateState hp hf j (n + 1) hn).u k
      rw [show (old.nu (by omega) hf k hvalid).u k = old.u k + 1 by
        simp [nu]]
      rw [show old.u k = 0 by exact hvalid]
      change 1 = (if n + 1 = f - 1 then 1
        else if (k - j).val = 0 then p - 1
        else if (k - j).val ≤ n + 1 then 1
        else if (k - j).val = n + 1 + 1 then 0 else p)
      rw [hkval]
      split <;> simp
    · by_cases hik1 : i = k + 1
      · subst i
        change (old.nu (by omega) hf k hvalid).u (k + 1) =
          (steinbergToBarsottiTateState hp hf j (n + 1) hn).u (k + 1)
        rw [show (old.nu (by omega) hf k hvalid).u (k + 1) = p - old.u (k + 1) by
          simp [nu, hik]]
        by_cases hlast : n + 1 = f - 1
        · have hk1 : k + 1 = j := by
            have hnf : n + 2 = f := by omega
            calc
              k + 1 = j + ((n + 2 : Nat) : ZMod f) := by
                dsimp only [k]
                push_cast
                ring
              _ = j + (f : ZMod f) := by rw [hnf]
              _ = j := by rw [ZMod.natCast_self]; ring
          have hold : old.u (k + 1) = p - 1 := by
            rw [hk1]
            dsimp only [old, steinbergToBarsottiTateState]
            rw [if_neg (by omega)]
            simp
          have hnew :
              (steinbergToBarsottiTateState hp hf j (n + 1) hn).u (k + 1) = 1 := by
            dsimp only [steinbergToBarsottiTateState]
            rw [if_pos hlast]
          rw [hold, hnew]
          omega
        · have hn2lt : n + 2 < f := by omega
          have hk1diff : k + 1 - j = ((n + 2 : Nat) : ZMod f) := by
            dsimp only [k]
            push_cast
            ring
          have hk1val : (k + 1 - j).val = n + 2 := by
            rw [hk1diff, ZMod.val_natCast_of_lt hn2lt]
          change p - (if n = f - 1 then 1
            else if (k + 1 - j).val = 0 then p - 1
            else if (k + 1 - j).val ≤ n then 1
            else if (k + 1 - j).val = n + 1 then 0 else p) =
            (if n + 1 = f - 1 then 1
            else if (k + 1 - j).val = 0 then p - 1
            else if (k + 1 - j).val ≤ n + 1 then 1
            else if (k + 1 - j).val = n + 1 + 1 then 0 else p)
          rw [if_neg (by omega), if_neg hlast, hk1val]
          simp
      · have hrepr : i = j + (((i - j).val : Nat) : ZMod f) := by
          rw [ZMod.natCast_zmod_val]
          ring
        have hneFront : (i - j).val ≠ n + 1 := by
          intro h
          apply hik
          rw [hrepr, h]
        have hneNext : (i - j).val ≠ n + 2 := by
          intro h
          apply hik1
          rw [hrepr, h]
          dsimp only [k]
          push_cast
          ring
        rw [show (old.nu (by omega) hf k hvalid).u i = old.u i by
          simp [nu, hik, hik1]]
        change (if n = f - 1 then 1 else if (i - j).val = 0 then p - 1
          else if (i - j).val ≤ n then 1
          else if (i - j).val = n + 1 then 0 else p) =
          (if n + 1 = f - 1 then 1 else if (i - j).val = 0 then p - 1
          else if (i - j).val ≤ n + 1 then 1
          else if (i - j).val = n + 2 then 0 else p)
        rw [if_neg (by omega)]
        by_cases hlast : n + 1 = f - 1
        · rw [if_pos hlast]
          have hk1 : k + 1 = j := by
            have hnf : n + 2 = f := by omega
            calc
              k + 1 = j + ((n + 2 : Nat) : ZMod f) := by
                dsimp only [k]
                push_cast
                ring
              _ = j + (f : ZMod f) := by rw [hnf]
              _ = j := by rw [ZMod.natCast_self]; ring
          have hneZero : (i - j).val ≠ 0 := by
            intro hzero
            have hsub : i - j = 0 := (ZMod.val_eq_zero (i - j)).mp hzero
            have hij : i = j := sub_eq_zero.mp hsub
            apply hik1
            rw [hij, hk1]
          have hvalLt := ZMod.val_lt (i - j)
          rw [if_neg hneZero, if_pos (by omega)]
        · rw [if_neg hlast]
          by_cases hzero : (i - j).val = 0
          · rw [if_pos hzero, if_pos hzero]
          · rw [if_neg hzero, if_neg hzero]
            by_cases hle : (i - j).val ≤ n
            · rw [if_pos hle, if_pos (by omega)]
            · rw [if_neg hle, if_neg hneFront]
              have hnotleNext : ¬(i - j).val ≤ n + 1 := by omega
              rw [if_neg hnotleNext, if_neg hneNext]
  · by_cases hlast : n + 1 = f - 1
    · have hk1 : k + 1 = j := by
        have hnf : n + 2 = f := by omega
        calc
          k + 1 = j + ((n + 2 : Nat) : ZMod f) := by
            dsimp only [k]
            push_cast
            ring
          _ = j + (f : ZMod f) := by rw [hnf]
          _ = j := by rw [ZMod.natCast_self]; ring
      have hrec := inversePower_succ p f (by omega) hf k
      rw [hk1] at hrec
      have holdt : old.t = inversePower p f hf j := by
        dsimp only [old, steinbergToBarsottiTateState]
        rw [if_neg (by omega)]
      have holdsucc : old.u (k + 1) = p - 1 := by
        rw [hk1]
        dsimp only [old, steinbergToBarsottiTateState]
        rw [if_neg (by omega)]
        simp
      have hnewt : (steinbergToBarsottiTateState hp hf j (n + 1) hn).t = 0 := by
        dsimp only [steinbergToBarsottiTateState]
        rw [if_pos hlast]
      change old.t - inversePower p f hf k +
          (old.u (k + 1) : ZMod (p ^ f - 1)) * inversePower p f hf (k + 1) =
        (steinbergToBarsottiTateState hp hf j (n + 1) hn).t
      rw [holdt, holdsucc, hk1, hnewt]
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast
      linear_combination hrec
    · have hrec := inversePower_succ p f (by omega) hf k
      have hn2lt : n + 2 < f := by omega
      have hk1diff : k + 1 - j = ((n + 2 : Nat) : ZMod f) := by
        dsimp only [k]
        push_cast
        ring
      have hk1val : (k + 1 - j).val = n + 2 := by
        rw [hk1diff, ZMod.val_natCast_of_lt hn2lt]
      have holdt : old.t = inversePower p f hf j := by
        dsimp only [old, steinbergToBarsottiTateState]
        rw [if_neg (by omega)]
      have holdsucc : old.u (k + 1) = p := by
        dsimp only [old, steinbergToBarsottiTateState]
        rw [if_neg (by omega), hk1val]
        simp
      have hnewt : (steinbergToBarsottiTateState hp hf j (n + 1) hn).t =
          inversePower p f hf j := by
        dsimp only [steinbergToBarsottiTateState]
        rw [if_neg hlast]
      change old.t - inversePower p f hf k +
          (old.u (k + 1) : ZMod (p ^ f - 1)) * inversePower p f hf (k + 1) =
        (steinbergToBarsottiTateState hp hf j (n + 1) hn).t
      rw [holdt, holdsucc, hnewt]
      linear_combination hrec

/-- The `f - 1` cyclic `nu` operations carry a theta preimage of the
canonical Steinberg phantom weight to the canonical Barsotti--Tate weight. -/
theorem thetaPreimage_nuChain_barsottiTate {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.ThetaValid j)
    (hTheta : sigma.theta hf j valid = steinberg p f 0) :
    NuChain (by omega) hf (j + 1) (f - 1) sigma
      (barsottiTate p f (by omega) 0) := by
  rcases sourceCoordinates_of_theta_eq_steinberg hp hf sigma j valid hTheta with
    ⟨huj, huj1, hother, ht⟩
  have hstates : ∀ n (hn : n ≤ f - 1),
      NuChain (by omega) hf (j + 1) n sigma
        (steinbergToBarsottiTateState hp hf j n hn) := by
    intro n
    induction n with
    | zero =>
        intro hn
        change steinbergToBarsottiTateState hp hf j 0 hn = sigma
        exact steinbergToBarsottiTateState_zero hp hf sigma j huj huj1 hother ht
    | succ n ih =>
        intro hn
        change ∃ mid,
          NuChain (by omega) hf (j + 1) n sigma mid ∧
            ∃ stepValid : mid.NuValid (j + 1 + (n : ZMod f)),
              steinbergToBarsottiTateState hp hf j (n + 1) hn =
                mid.nu (by omega) hf (j + 1 + (n : ZMod f)) stepValid
        have hprev := ih (by omega : n ≤ f - 1)
        rcases steinbergToBarsottiTateState_succ hp hf j n hn with
          ⟨stepValid, hstep⟩
        have hindex : j + 1 + (n : ZMod f) = j + (n + 1 : Nat) := by
          push_cast
          ring
        refine ⟨steinbergToBarsottiTateState hp hf j n (by omega), hprev, ?_⟩
        rw [hindex]
        exact ⟨stepValid, hstep.symm⟩
  have hlast := hstates (f - 1) le_rfl
  rw [steinbergToBarsottiTateState_last hp hf j] at hlast
  exact hlast

/-- The phantom encoding of the canonical Barsotti--Tate Hodge type. -/
@[simp]
theorem ofHodge_barsottiTate {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) :
    ofHodge hf (PBoundedHodgeType.barsottiTate hp) =
      barsottiTate p f (by omega) 0 :=
  ofHodge_toHodge hp hf _

/-- The phantom encoding of the canonical Steinberg Hodge type. -/
@[simp]
theorem ofHodge_steinberg {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) :
    ofHodge hf (PBoundedHodgeType.steinberg (p := p) (f := f)) =
      steinberg p f 0 :=
  ofHodge_toHodge hp hf _

end PhantomWeight

namespace PBoundedHodgeType

/-- If `theta_j r` is Steinberg, the displayed chain of exactly `f - 1`
successive `nu` operations beginning at `j + 1` lands in the
Barsotti--Tate translation class. -/
-- KLSposet.PBoundedHodgeType.steinbergToBarsottiTate_nuChain formalizes \label{eq:St-to-BT} in poset.tex.
theorem steinbergToBarsottiTate_nuChain {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (r : PBoundedHodgeType p f) (j : ZMod f) (valid : r.ThetaValid j)
    (hTheta : r.theta hf j valid = steinberg (p := p) (f := f)) :
    ∃ s, NuChain (by omega) hf (j + 1) (f - 1) r s ∧
      TranslationEquivalent hf (barsottiTate hp) s := by
  have hThetaEncoding :
      (PhantomWeight.ofHodge hf r).theta hf j
          ((PhantomWeight.thetaValid_iff_ofHodge hf r j).mp valid) =
        PhantomWeight.steinberg p f 0 := by
    calc
      _ = PhantomWeight.ofHodge hf (r.theta hf j valid) :=
        (PhantomWeight.ofHodge_theta hf r j valid).symm
      _ = PhantomWeight.ofHodge hf (steinberg (p := p) (f := f)) := by
        rw [hTheta]
      _ = PhantomWeight.steinberg p f 0 :=
        PhantomWeight.ofHodge_steinberg hp hf
  have hPhantomChain := PhantomWeight.thetaPreimage_nuChain_barsottiTate
    hp hf (PhantomWeight.ofHodge hf r) j
      ((PhantomWeight.thetaValid_iff_ofHodge hf r j).mp valid) hThetaEncoding
  rcases PhantomWeight.liftNuChain (by omega) hf (j + 1) (f - 1) r
      (PhantomWeight.barsottiTate p f (by omega) 0) hPhantomChain with
    ⟨s, hChain, hs⟩
  refine ⟨s, hChain, ?_⟩
  apply (PhantomWeight.translationEquivalent_iff_ofHodge_eq hf _ _).mpr
  rw [PhantomWeight.ofHodge_barsottiTate hp hf, hs]

end PBoundedHodgeType

end KLSposet
