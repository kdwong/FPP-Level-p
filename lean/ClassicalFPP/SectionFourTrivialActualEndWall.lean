import ClassicalFPP.SectionFourTrivialEndCayleyCoordinates
import ClassicalFPP.SectionFourTrivialRelativeWallPair
import ClassicalFPP.SplitSymplecticEndNormalization
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter
import ClassicalFPP.SectionFourTrivialAlgebraicEndGradeReflection

/-! The actual symplectic end radical and its half-density. -/

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {I U : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  (e : I ⊕ U ≃ Fin n) (ε : Fin n → Bool) (i : I) (x y : Fin n → ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "Ax" => Fin n ⊕ Fin n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "sp" a:arg => LieAlgebra.Symplectic.sp a ℂ
local notation "A" => symplecticComplexification (I := Fin n)
local notation "σ" => exchangeSignedAxes ε
local notation "s" => exchangeAxisSign ε
local notation "G" => exchangeSignChangeLieEquiv ε
local notation "F" => (endCayleyLieEquiv (I := I))
local notation "ι" => (fun a : I ⊕ I ↦ endBlockAxes e (Sum.inl a))
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation "D" => ((p x).comap (l y).incl)
local notation "W" => (LinearMap.range (lemma47SplitRelativeData x).radicalEmbedding ⊓ (l y).toSubmodule : Submodule ℂ g)

/-- The end block in the original symplectic Lie algebra, in its native
split coordinates with the prescribed signs. -/
def nativeEndWallLie : sp I →ₗ⁅ℂ⁆ g :=
  (A).symm.toLieHom.comp ((G).toLieHom.comp (endSymplecticBlock e))

local notation "j₀" => nativeEndWallLie e ε

/-- The end block written in the coordinates of the local compact calculation. -/
def endWallLie : sp I →ₗ⁅ℂ⁆ g := (j₀).comp (F).symm.toLieHom

local notation "endEmbedding" => endWallLie e ε

theorem nativeEndWallLie_entry (X : sp I) (a b : Ax) :
    (A (j₀ X)).val (σ a) (σ b) = (s a * s b) * (endSymplecticBlock e X).val a b := by
  change (A ((A).symm (G (endSymplecticBlock e X)))).val (σ a) (σ b) = _
  rw [(A).apply_symm_apply, exchangeSignChangeLieEquiv_entry]

/-- The active end block lies in the original wall Levi when the
coarsened grading is zero on the block. -/
theorem endWallLie_mem_levi (hz : ∀ a : I ⊕ I, w y (σ (ι a)) = 0) (X : sp I) :
    endEmbedding X ∈ l y := by
  change A (j₀ ((F).symm X)) ∈ lemma47SplitLeviMatrixLie y
  apply (mem_lemma47SplitLeviMatrixLie y _).mpr
  intro a b hab
  obtain ⟨a, rfl⟩ := (σ).surjective a
  obtain ⟨b, rfl⟩ := (σ).surjective b
  obtain ⟨a, rfl⟩ := (endBlockAxes e).surjective a
  obtain ⟨b, rfl⟩ := (endBlockAxes e).surjective b
  rw [nativeEndWallLie_entry, endSymplecticBlock_entry]
  rcases a with a | a <;> rcases b with b | b
  · exact (hab ((hz a).trans (hz b).symm)).elim
  all_goals simp

/-- The end block in native coordinates lies in every Levi with zero
grade on the chosen symplectic coordinate pairs. -/
theorem nativeEndWallLie_mem_levi (hz : ∀ a : I ⊕ I, w y (σ (ι a)) = 0) (X : sp I) :
    j₀ X ∈ l y := by
  have h := endWallLie_mem_levi e ε y hz (F X)
  change j₀ ((F).symm (F X)) ∈ l y at h
  rwa [(F).symm_apply_apply] at h

/-- The signed end action on the coarser Levi, in the coordinates of
the compact transition. -/
def endWallLeviLie (hz : ∀ a : I ⊕ I, w y (σ (ι a)) = 0) : sp I →ₗ⁅ℂ⁆ l y where
  toLinearMap := (endEmbedding).toLinearMap.codRestrict (l y).toSubmodule
    (endWallLie_mem_levi e ε y hz)
  map_lie' := fun {X Y} ↦ Subtype.ext ((endEmbedding).map_lie X Y)

/-- The end reflection provides exactly the native root support in the
common coarsening. The zero grade consists of the designated residual
axes. -/
theorem exists_endWall_grading {a : ℝ} (ha : 0 < a)
    (hp : ∀ b : Ax, w x (σ b) = a ↔ b = ι (.inl i))
    (hn : ∀ b : Ax, w x (σ b) = -a ↔ b = ι (.inr i))
    (hz : ∀ b : Ax, w x (σ b) = 0 ↔ ∃ u : I ⊕ I, u ≠ .inl i ∧ u ≠ .inr i ∧ b = ι u)
    (hgap : ∀ b : Ax, -a ≤ w x b → w x b ≤ a → w x b = -a ∨ w x b = 0 ∨ w x b = a) :
    ∃ x' y' : Fin n → ℝ,
      (∀ b : I ⊕ I, w y' (σ (ι b)) = 0) ∧
      (∀ b c : Ax, w y' b < w y' c → w x b < w x c ∧ w x' b < w x' c) ∧
      (∀ b c : Ax, w x' b = w x' c ↔ w x b = w x c) ∧
      ∀ b c : Ax, (w x (σ c) < w x (σ b) ∧ w y' (σ b) = w y' (σ c)) ↔
        ∃ u v : I ⊕ I, b = ι u ∧ c = ι v ∧ nativeEndRootSupport i u v := by
  obtain ⟨x', y', hmerge, hmono, heq, _, hlost⟩ := exists_algebraic_endGradeReflection x ha hgap
  refine ⟨x', y', ?_, hmono, heq, ?_⟩
  · intro b
    have h : w x (σ (ι b)) = -a ∨ w x (σ (ι b)) = 0 ∨ w x (σ (ι b)) = a := by
      by_cases hp' : b = .inl i
      · subst b
        exact Or.inr (Or.inr ((hp _).mpr rfl))
      · by_cases hn' : b = .inr i
        · subst b
          exact Or.inl ((hn _).mpr rfl)
        · exact Or.inr (Or.inl ((hz _).mpr ⟨b, hp', hn', rfl⟩))
    apply hmerge <;> rcases h with h | h | h <;> linarith
  · intro b c
    rw [eq_comm (a := w y' (σ b)), hlost]
    simp only [hp, hn, hz]
    constructor
    · rintro (⟨hc, ⟨u, hup, hun, hb⟩⟩ | ⟨⟨v, hvp, hvn, hc⟩, hb⟩ | ⟨hc, hb⟩)
      · exact ⟨u, .inr i, hb, hc, Or.inr ⟨rfl, hun⟩⟩
      · exact ⟨.inl i, v, hb, hc, Or.inl ⟨rfl, hvp⟩⟩
      · exact ⟨.inl i, .inr i, hb, hc, Or.inl ⟨rfl, Sum.inr_ne_inl⟩⟩
    · rintro ⟨u, v, rfl, rfl, h | h⟩
      · obtain ⟨rfl, hv⟩ := h
        by_cases hv' : v = .inr i
        · subst v
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨v,hv,hv',rfl⟩,rfl⟩)
      · obtain ⟨rfl, hu⟩ := h
        by_cases hu' : u = .inl i
        · subst u
          exact Or.inr (Or.inr ⟨rfl,rfl⟩)
        · exact Or.inl ⟨rfl,⟨u,hu',hu,rfl⟩⟩
variable
  (hwall : ∀ a b : Fin n ⊕ Fin n,
    (w x (exchangeSignedAxes ε b) < w x (exchangeSignedAxes ε a) ∧
      w y (exchangeSignedAxes ε a) = w y (exchangeSignedAxes ε b)) ↔
    ∃ u v : I ⊕ I, a = endBlockAxes e (.inl u) ∧ b = endBlockAxes e (.inl v) ∧
      nativeEndRootSupport i u v)

include hwall in
private theorem nativeEndWall_mem_relativeRadical (X : nativeEndRadical i) : j₀ X.val ∈ W := by
  refine (splitRelativeWallRadical_mem_iff x y (j₀ X.val)).mpr ?_
  intro a b h
  obtain ⟨a, rfl⟩ := (σ).surjective a
  obtain ⟨b, rfl⟩ := (σ).surjective b
  obtain ⟨a, rfl⟩ := (endBlockAxes e).surjective a
  obtain ⟨b, rfl⟩ := (endBlockAxes e).surjective b
  apply (hwall _ _).mpr
  rw [nativeEndWallLie_entry, endSymplecticBlock_entry] at h
  have h₀ : Matrix.fromBlocks X.val.val 0 0 0 a b ≠ 0 := fun he ↦ h (by rw [he, mul_zero])
  rcases a with a | a <;> rcases b with b | b
  · exact ⟨a, b, rfl, rfl, (mem_nativeEndRadical i X.val).mp X.property a b h₀⟩
  all_goals exact (h₀ rfl).elim

include hwall in
private theorem nativeEndWall_radical_preimage (Y : ↥(W)) :
    ∃ X : nativeEndRadical i, j₀ X.val = Y.val := by
  let Z := (G).symm (A Y.val)
  have hZ (a b : Ax) (h : Z.val a b ≠ 0) :
      ∃ u v : I ⊕ I, a = ι u ∧ b = ι v ∧ nativeEndRootSupport i u v := by
    apply (hwall a b).mp
    apply (splitRelativeWallRadical_mem_iff x y Y.val).mp Y.property (σ a) (σ b)
    rw [← show G Z = A Y.val from (G).apply_symm_apply _, exchangeSignChangeLieEquiv_entry]
    have hs (a : Ax) : s a ≠ 0 := by
      intro h₀
      simpa [h₀] using exchangeAxisSign_sq ε a
    exact mul_ne_zero (mul_ne_zero (hs a) (hs b)) h
  obtain ⟨X, hX⟩ := exists_endSymplecticBlock_of_support e Z (fun a b h ↦ by
    obtain ⟨u,v,hu,hv,_⟩ := hZ a b h
    exact ⟨⟨u,hu.symm⟩, ⟨v,hv.symm⟩⟩)
  have hX₀ : X ∈ nativeEndRadical i := by
    rw [mem_nativeEndRadical]
    intro a b h
    have hz : Z.val (ι a) (ι b) ≠ 0 := by rwa [← hX, endSymplecticBlock_entry]
    obtain ⟨u,v,hu,hv,hs⟩ := hZ (ι a) (ι b) hz
    have ha : a = u := Sum.inl.inj ((endBlockAxes e).injective hu)
    have hb : b = v := Sum.inl.inj ((endBlockAxes e).injective hv)
    simpa only [ha,hb] using hs
  refine ⟨⟨X, hX₀⟩, ?_⟩
  change (A).symm (G (endSymplecticBlock e X)) = Y.val
  exact (congrArg (fun u ↦ (A).symm (G u)) hX).trans <|
    (congrArg (fun u ↦ (A).symm u) ((G).apply_symm_apply (A Y.val))).trans
      ((A).symm_apply_apply Y.val)

private def equivOntoSubmodule {V₀ V₁ : Type*}
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    (f : V₀ →ₗ[ℂ] V₁) (W₀ : Submodule ℂ V₁)
    (hf : Function.Injective f) (hin : ∀ v, f v ∈ W₀)
    (hout : ∀ u₁ : W₀, ∃ v, f v = u₁.val) : V₀ ≃ₗ[ℂ] W₀ :=
  LinearEquiv.ofBijective (f.codRestrict W₀ hin)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun u₁ ↦
      (hout u₁).elim fun v hv ↦ ⟨v, Subtype.ext hv⟩⟩

private theorem nativeEndWallLie_injective : Function.Injective (j₀) :=
  (A).symm.injective.comp ((G).injective.comp (endSymplecticBlock_injective e))

include hwall in
/-- The nilradical in the original wall Levi is exactly the extension
of the native symplectic end radical. -/
def nativeEndWallRadicalEquiv : nativeEndRadical i ≃ₗ[ℂ] ↥(W) :=
  equivOntoSubmodule ((j₀).toLinearMap.comp (nativeEndRadical i).subtype) W
    ((nativeEndWallLie_injective e ε).comp Subtype.val_injective)
    (nativeEndWall_mem_relativeRadical e ε i x y hwall)
    (nativeEndWall_radical_preimage e ε i x y hwall)

include hwall in
/-- Coordinates on the actual end radical in the model of the local
transition formula. -/
def endWallRadicalEquiv : endNilpotentSpace i ≃ₗ[ℂ] ↥(W) :=
  (endNilpotentEquiv i).symm.trans ((endCayleyPerpEquiv i).symm.trans
    ((nativeEndRadicalEquiv i).trans (nativeEndWallRadicalEquiv e ε i x y hwall)))

private def endNilpotentSymplectic (Z : endNilpotentSpace i) : sp I :=
  ⟨Z.val, by
    have h := endNilpotentLinear_mem_symplectic i ((endNilpotentEquiv i).symm Z).val
    have he := congrArg Subtype.val ((endNilpotentEquiv i).apply_symm_apply Z)
    change endNilpotentLinear i ((endNilpotentEquiv i).symm Z).val = Z.val at he
    rwa [he] at h⟩

theorem endWallRadicalEquiv_apply (Z : endNilpotentSpace i) :
    (endWallRadicalEquiv e ε i x y hwall Z : g) = endEmbedding (endNilpotentSymplectic i Z) := by
  let u := (endCayleyPerpEquiv i).symm ((endNilpotentEquiv i).symm Z)
  change j₀ (nativeEndNilpotentLie i u.val) = j₀ ((F).symm _)
  congr 1
  apply (F).injective
  have h : F (nativeEndNilpotentLie i u.val) = endNilpotentSymplectic i Z := by
    apply Subtype.ext
    rw [endCayley_nativeNilpotent, show endCayleyPerpEquiv i u = (endNilpotentEquiv i).symm Z from
      (endCayleyPerpEquiv i).apply_symm_apply _]
    exact congrArg Subtype.val ((endNilpotentEquiv i).apply_symm_apply Z)
  exact h.trans ((F).apply_symm_apply (endNilpotentSymplectic i Z)).symm

local notation:max "C" x:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x)
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x

variable (φ : (C y) →ₐc[ℂ] (C x)) (hφ : φ.comp (r y) = r x) (hBx : AlgebraicPointsSeparate (C x))
    (hxy : ∀ a b : Fin n ⊕ Fin n, w y a < w y b → w x a < w x b)

local notation "N" => lemma47SplitWallNormalizedData x y φ hφ hBx hxy

include hwall in
/-- The half-density of the actual symplectic end wall is the end line
character multiplied by the size of the active symplectic block. -/
theorem endWall_halfDensity (Y : endLineStabilizer i) (X : D)
    (hX : X.val.val = endEmbedding ⟨Y.val, Y.property.1⟩) :
    (N).halfDensity.differential X = (Fintype.card I : ℂ) * endLineCharacter i Y := by
  let E := endWallRadicalEquiv e ε i x y hwall
  let T := endParabolicAdjoint i Y
  have hT (Z : endNilpotentSpace i) : (E (T Z) : g) = ⁅X.val.val, (E Z : g)⁆ := by
    have he : endNilpotentSymplectic i (T Z) =
        ⁅(⟨Y.val, Y.property.1⟩ : sp I), endNilpotentSymplectic i Z⁆ :=
      Subtype.ext (endParabolicAdjoint_apply i Y Z)
    rw [endWallRadicalEquiv_apply, endWallRadicalEquiv_apply, hX]
    exact (congrArg (fun U ↦ endEmbedding U) he).trans ((endEmbedding).map_lie _ _)
  have hE (Z : ↥(W)) : ((E.conj T) Z : g) = ⁅X.val.val, Z.val⁆ := by
    change (E (T (E.symm Z)) : g) = ⁅X.val.val, Z.val⁆
    exact (hT (E.symm Z)).trans
      (congrArg (fun radicalVector : ↥(W) ↦ ⁅X.val.val, radicalVector.val⁆) (E.apply_symm_apply Z))
  have h := lemma47SplitWall_halfDensity_of_radicalCoordinates x y φ hφ hBx hxy X
    (LinearEquiv.refl ℂ ↥(W)) (E.conj T) hE
  exact h.trans ((congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) (LinearMap.trace_conj' T E)).trans
    (half_endParabolicAdjoint_trace i Y))

section FineParabolic

open scoped BigOperators

local notation "P₀" => (Sum.inl i : I ⊕ I)
local notation "Q₀" => (Sum.inr i : I ⊕ I)

variable (a : ℝ) (ha : 0 < a)
  (hgrade : ∀ b : I ⊕ I, w x (exchangeSignedAxes ε (endBlockAxes e (.inl b))) =
    if b = Sum.inl i then a else if b = Sum.inr i then -a else 0)

include ha hgrade in
/-- The end line stabilizer maps into the actual fine parabolic. -/
theorem endWallLie_mem_parabolic (Y : endLineStabilizer i) : endEmbedding ⟨Y.val, Y.property.1⟩ ∈ p x := by
  let Z := (F).symm (⟨Y.val, Y.property.1⟩ : sp I)
  let eigenvalue := endLineCharacter i Y
  have hZ : Z.val *ᵥ nativeEndLine i = eigenvalue • nativeEndLine i := endCayley_preimage_line i Y
  have hCol (b : I ⊕ I) : Z.val b P₀ = if b = P₀ then eigenvalue else 0 := by
    have ht := hZ
    rw [nativeEndLine, Matrix.mulVec_single_one] at ht
    simpa [Matrix.col_apply, Pi.smul_apply, Pi.single_apply, mul_ite, eq_comm] using congrFun ht b
  have hRow := nativeEnd_dual_row i Z eigenvalue hZ
  intro row q hpq
  change (A (j₀ Z)).val row q = 0
  obtain ⟨row,rfl⟩ := (σ).surjective row
  obtain ⟨q,rfl⟩ := (σ).surjective q
  obtain ⟨row,rfl⟩ := (endBlockAxes e).surjective row
  obtain ⟨q,rfl⟩ := (endBlockAxes e).surjective q
  rw [nativeEndWallLie_entry, endSymplecticBlock_entry]
  rcases row with row | row <;> rcases q with q | q
  · have hh : w x (σ (ι row)) < w x (σ (ι q)) := neg_lt_neg_iff.mp hpq
    have hp'q : row ≠ q := fun h ↦ (lt_irrefl _) (h ▸ hh)
    have hz : Z.val row q = 0 := by
      by_cases h : row = Q₀
      · subst row
        rw [hRow, if_neg hp'q.symm]
      · by_cases h' : q = P₀
        · subst q
          rw [hCol, if_neg hp'q]
        · have hp' : 0 ≤ w x (σ (ι row)) := by
            rw [hgrade, if_neg h]
            split_ifs <;> linarith
          have hq' : w x (σ (ι q)) ≤ 0 := by
            rw [hgrade, if_neg h']
            split_ifs <;> linarith
          exact (not_lt_of_ge (hq'.trans hp') hh).elim
    simp [hz]
  all_goals simp

include ha hgrade in
/-- On a positive fine fibre only the original active line contributes
to the determinant trace of an end stabilizer. -/
theorem endWall_fineFibreTrace (b : ℝ) (hb : 0 < b) (Y : endLineStabilizer i) (X : p x)
    (hX : X.val = endEmbedding ⟨Y.val, Y.property.1⟩) :
    lemma47SplitFibreTrace x b (lemma47OriginalSplitLeviProjection n x X) =
      if a = b then endLineCharacter i Y else 0 := by
  classical
  let Z := (F).symm (⟨Y.val, Y.property.1⟩ : sp I)
  change (∑ j : lemma47SplitFibre x b, (A ((lemma47OriginalSplitLeviProjection n x) X).val).val j.val j.val) = _
  simp only [lemma47OriginalSplitLeviProjection_entry, if_pos rfl]
  rw [hX]
  let fibre : Ax → Prop := fun a ↦ w x a = b
  let diagonal : Ax → ℂ := fun a ↦ (A (j₀ Z)).val a a
  let indices := Finset.univ.filter fibre
  have hindices (a : Ax) : a ∈ indices ↔ fibre a := by simp [indices]
  have hsum : (∑ a : {a : Ax // fibre a}, diagonal a.val) =
      ∑ a : Ax, if fibre a then diagonal a else 0 := by
    calc
      _ = ∑ a ∈ indices, diagonal a := (Finset.sum_subtype indices hindices diagonal).symm
      _ = _ := by simp only [indices, Finset.sum_filter]
  change (∑ a : {a : Ax // fibre a}, diagonal a.val) = _
  rw [hsum]
  change (∑ a : Ax, if w x a = b then (A (j₀ Z)).val a a else 0) = _
  rw [← (σ).sum_comp (fun a : Ax ↦ if w x a = b then (A (j₀ Z)).val a a else 0)]
  simp only [nativeEndWallLie_entry, exchangeAxisSign_sq, one_mul]
  rw [← (endBlockAxes e).sum_comp (fun j : Ax ↦ if w x (σ j) = b then (endSymplecticBlock e Z).val j j else 0)]
  simp only [endSymplecticBlock_entry, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
  have hdiag : Z.val P₀ P₀ = endLineCharacter i Y := by
    have h := endCayley_preimage_line i Y
    rw [nativeEndLine, Matrix.mulVec_single_one] at h
    simpa [Z, Matrix.col_apply, Pi.smul_apply, Pi.single_apply] using congrFun h P₀
  rw [← Fintype.sum_sum_type (fun j : I ⊕ I ↦ if w x (σ (ι j)) = b then Z.val j j else 0)]
  rw [show (fun j : I ⊕ I ↦ if w x (σ (ι j)) = b then Z.val j j else 0) =
    (fun j : I ⊕ I ↦ if j = P₀ then (if a = b then endLineCharacter i Y else 0) else 0) from by
      funext j
      rw [hgrade j]
      by_cases hj : j = P₀
      · subst j
        simp [hdiag]
      · rw [if_neg hj, if_neg hj]
        by_cases hj' : j = Q₀
        · rw [if_pos hj', if_neg (by linarith : -a ≠ b)]
        · rw [if_neg hj', if_neg hb.ne]]
  simp

include ha hgrade in
/-- Only the active split parameter occurs in the local end-wall
character, and it multiplies the same line character as the half-density. -/
theorem endWall_parameterDifferential {B : Type} [Fintype B]
    (c : B → ℝ) (hc : ∀ b, 0 < c b) (he : Function.Injective c)
    (t : B → ℂ) (i₀ : B) (hi₀ : c i₀ = a)
    (Y : endLineStabilizer i) (X : p x) (hX : X.val = endEmbedding ⟨Y.val, Y.property.1⟩) :
    (lemma47SplitDeterminantParameters x c t).differential X = t i₀ * endLineCharacter i Y := by
  classical
  rw [lemma47SplitDeterminantParameters_differential]
  simp only [endWall_fineFibreTrace e ε i x a ha hgrade _ (hc _) Y X hX, ← hi₀, he.eq_iff]
  simp [mul_ite]

variable (hz : ∀ b : I ⊕ I, w y (exchangeSignedAxes ε (endBlockAxes e (.inl b))) = 0)

local notation "ιL" => endWallLeviLie e ε y hz
local notation "Q" => lemma47SplitLeviPair y
local notation "L" => lemma47SplitLeviPair x

variable {B : Type} [Fintype B] (c : B → ℝ) (hc : ∀ b, 0 < c b) (he : Function.Injective c)
  (t : B → ℂ) (i₀ : B) (hi₀ : c i₀ = a)
  (Z : Representations.{0} (lemma47SplitLeviPair x))
  (ρ : LieAlgebra.Symplectic.sp {b : I // b ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ Z.V)

local notation "χ" => (lemma47SplitDeterminantParameters x c t).pullbackAlong
  (lemma47SplitWallParabolicInclusion x y) (lemma47SplitWallParabolicInclusion_tangent x y φ hφ hBx)
  (lemma47SplitWallParabolicInclusion_adjoint x y φ hφ hBx)
local notation "hQ" => lemma47SplitWallLevi_preservesBracket y
local notation "Std" => ((N).parameterFunctor χ hQ).obj Z
local notation "ev" => (N).parameterEvaluation hQ χ Z

local notation "incl" Y:arg => (ιL (⟨(Y : endLineStabilizer i).val, (Y).property.1⟩ : sp I))
local notation "inclPar" Y:arg => (⟨incl Y, endWallLie_mem_parabolic e ε i x a ha hgrade Y⟩ : D)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

include hwall hc he hi₀ in
/-- Evaluation of the actual symplectic end module in the active line
coordinates, with its complementary symplectic action retained. -/
theorem endWall_parameterEvaluation
    (hZ : ∀ (Y : endLineStabilizer i) z,
      Z.action ((N).parabolicData.projection (inclPar Y)) z = ρ (endResidualLieHom i Y) z)
    (Y : endLineStabilizer i) :
    let S := (Std)
    let evaluation := ev
    ∀ v : S.V, evaluation (S.action (incl Y) v) =
      endNormalizedInducingAction i ρ (t i₀) Y (evaluation v) := by
  intro S evaluation v
  let X : D := inclPar Y
  have hEval := (N).parameterEvaluation_action hQ χ Z X v
  have hν : (χ).differential X = t i₀ * endLineCharacter i Y :=
    endWall_parameterDifferential e ε i x a ha hgrade c hc he t i₀ hi₀ Y
      (lemma47SplitWallParabolicInclusion x y X) rfl
  have hHalf : (N).halfDensity.differential X = (Fintype.card I : ℂ) * endLineCharacter i Y :=
    endWall_halfDensity e ε i x y hwall φ hφ hBx hxy Y X rfl
  have hScalar : (N).halfDensity.differential X + (χ).differential X =
      (t i₀ + (Fintype.card I : ℂ)) * endLineCharacter i Y := by
    rw [hHalf, hν, add_mul, add_comm]
  rw [endNormalizedInducingAction_apply]
  exact hEval.trans (congrArg₂ (· + ·) (hZ Y (evaluation v))
    (congrArg (fun scalar : ℂ ↦ scalar • evaluation v) hScalar))

end FineParabolic

end ClassicalFPP.SectionFour
