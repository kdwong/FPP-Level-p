import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLeviConjugation
import ClassicalFPP.SplitDiscreteSeries
import ClassicalFPP.SectionFourTrivialModularTrace
import ClassicalFPP.SectionFourTrivialInducingPositiveForm
import ClassicalFPP.SectionFourOrdinaryInducingForm

/-! Positive inducing forms on the real split Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction RealPlane
open Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w₀" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a

local notation:max "l₀" a:arg => lemma47SplitLeviMatrixLie (S := ℝ) a
variable {d x : Fin n → ℝ} {C h : Type} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing h] [LieAlgebra ℂ h] {Q : GKCoordinates C h} [Q.Presentation]

/-- Positivity on a coefficient, with the real split Levi acting by
skew-adjoint operators through the specified projection. -/
def HasRealSplitForm (d : Fin n → ℝ) (j : l d →ₗ⁅ℂ⁆ h) (Z : Representations.{0} Q) : Prop :=
  ∃ b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
    ∀ (Y : l₀ d) (X : l d), X.val = (1 : ℂ) ⊗ₜ[ℝ] Y.val → ∀ v w,
      b (Z.action (j X) v) w + b v (Z.action (j X) w) = 0

/-- Restrict a positive inducing form to a submodule. -/
theorem HasRealSplitForm.of_injection {Z W : Representations.{0} Q}
    {j : l d →ₗ⁅ℂ⁆ h} (f : Z ⟶ W) (hf : Function.Injective (Representations.linearMap f))
    (hW : HasRealSplitForm d j W) :
    HasRealSplitForm d j Z := by
  obtain ⟨b, hs, hp, ha⟩ := hW
  let F := Representations.linearMap f
  refine ⟨(b.comp F).compl₂ F, ⟨fun x y ↦ hs.eq (F x) (F y)⟩,
    fun x hx ↦ hp _ (fun he ↦ hx (hf (he.trans (map_zero F).symm))), ?_⟩
  intro Y X hX v w
  have he (u : Z.V) : F (Z.action (j X) u) = W.action (j X) (F u) := GK.lie f (j X) u
  change b (F (Z.action (j X) v)) (F w) + b (F v) (F (Z.action (j X) w)) = 0
  rw [he, he]
  exact ha Y X hX _ _

private theorem pullback_skew_form
    {V W S T : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (F : W ≃ₗ[ℂ] V) (A : S → Module.End ℂ V) (bAct : T → Module.End ℂ W)
    (φ : T → S) (ok : S → Prop) (ok' : T → Prop)
    (hφ : ∀ t, ok' t → ok (φ t)) (hF : ∀ t v, F (bAct t v) = A (φ t) (F v))
    (h : ∃ b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, b.IsSymm ∧
      (∀ v ≠ 0, 0 < (b v v).re) ∧ ∀ t, ok t → ∀ v w, b (A t v) w + b v (A t w) = 0) :
    ∃ b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, b.IsSymm ∧
      (∀ v ≠ 0, 0 < (b v v).re) ∧ ∀ t, ok' t → ∀ v w, b (bAct t v) w + b v (bAct t w) = 0 := by
  obtain ⟨b,hs,hp,hb⟩ := h
  let f := F.toLinearMap
  refine ⟨(b.comp f).compl₂ f, ⟨fun v w ↦ hs.eq (F v) (F w)⟩,
    fun v hv ↦ hp (F v) (fun he ↦ hv (F.injective (he.trans (map_zero F).symm))), ?_⟩
  intro t ht v w
  exact (congrArg₂ (fun x y ↦ b x (F w) + b (F v) y) (hF t v) (hF t w)).trans
    (hb (φ t) (hφ t ht) (F v) (F w))

private theorem real_split_form_on_associated_carrier
    {Z : Representations.{0} (L x)} {W : Representations.{0} (L d)}
    (same : ∀ i j, w₀ x i = w₀ x j ↔ w₀ d i = w₀ d j)
    (F : W.V ≃ₗ[ℂ] Z.V)
    (hF : ∀ X v, F (W.action X v) =
      Z.action (lemma47AssociatedLeviLieMap x d same X) (F v))
    (hZ : HasRealSplitForm (Q := L x) x LieHom.id Z) :
    HasRealSplitForm (Q := L d) d LieHom.id W := by
  let ok (g : Fin n → ℝ) (X : l g) := ∃ Y : l₀ g, X.val = (1 : ℂ) ⊗ₜ[ℝ] Y.val
  let φ := lemma47AssociatedLeviLieMap x d same
  have hφ (X : l d) (hX : ok d X) : ok x (φ X) := by
    obtain ⟨Y,hY⟩ := hX
    have hm : Y.val ∈ l₀ x := by
      apply (mem_lemma47SplitLeviMatrixLie x Y.val).mpr
      intro i j hij
      exact (mem_lemma47SplitLeviMatrixLie d Y.val).mp Y.property i j
        (fun he ↦ hij ((same i j).mpr he))
    exact ⟨⟨Y.val,hm⟩,hY⟩
  obtain ⟨b,hs,hp,hb⟩ := hZ
  have hz : ∃ h : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, h.IsSymm ∧
      (∀ v ≠ 0, 0 < (h v v).re) ∧
      ∀ X, ok x X → ∀ v w, h (Z.action X v) w + h v (Z.action X w) = 0 :=
    ⟨b,hs,hp,fun X ⟨Y,hY⟩ ↦ hb Y X hY⟩
  obtain ⟨bW,hB,hpos,hskew⟩ := pullback_skew_form F Z.action W.action φ (ok x) (ok d) hφ hF hz
  exact ⟨bW,hB,hpos,fun Y X hX ↦ hskew X ⟨Y,hX⟩⟩

/-- Reordering the split blocks preserves the same real Lie algebra
inside the original symplectic matrix algebra. -/
theorem HasRealSplitForm.associated
    (same : ∀ i j, w₀ x i = w₀ x j ↔ w₀ d i = w₀ d j)
    (f : B x →ₐc[ℂ] B d) (hf : f.comp (r x) = r d)
    {Z : Representations.{0} (L x)} (hZ : HasRealSplitForm (Q := L x) x LieHom.id Z) :
    let W : Representations.{0} (L d) := (lemma47AssociatedLeviTransport x d same f hf).obj Z
    HasRealSplitForm (Q := L d) d LieHom.id W :=
  real_split_form_on_associated_carrier same (lemma47AssociatedLeviFibre x d same f hf Z)
    (fun _ _ ↦ rfl) hZ

private theorem skew_sub_add_imaginary {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x y v z w u : V)
    (h₁ : b x u + b v z = 0) (h₂ : b y u + b v w = 0) :
    b (x - Complex.I • y) u + b v (z + Complex.I • w) = 0 := by
  simp only [map_sub, map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, Complex.conj_I, map_add, map_smul, RingHom.id_apply]
  calc
    _ = (b x u + b v z) + Complex.I * (b y u + b v w) := by ring
    _ = 0 := by rw [h₁, h₂, mul_zero, add_zero]

/-- Sesquilinearity extends skew invariance on the real form to the
two conjugate infinitesimal actions on the complexification. -/
theorem HasRealSplitForm.complex_skew
    {j : l d →ₗ⁅ℂ⁆ h} {Z : Representations.{0} Q} (hZ : HasRealSplitForm d j Z) :
    ∃ b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ v ≠ 0, 0 < (b v v).re) ∧
      ∀ (X : l d) v u,
      b (Z.action (j ((splitLeviPairConjugation d).lie X)) v) u +
        b v (Z.action (j X) u) = 0 := by
  obtain ⟨b, hs, hp, ha⟩ := hZ
  refine ⟨b, hs, hp, ?_⟩
  intro X v u
  let Γ := splitLeviPairConjugation d
  have h := lemma47Split_real_levi_complexification d
  obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff (l₀ d) X.val).mp (h.symm ▸ X.property)
  let lift (Y : l₀ d) : l d := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, h ▸ ⟨(1 : ℂ) ⊗ₜ[ℝ] Y, rfl⟩⟩
  let R : l₀ d := ⟨_, hr⟩
  let S : l₀ d := ⟨_, hi⟩
  have hX : X = lift R + Complex.I • lift S := by
    apply Subtype.ext
    change X.val = (1 : ℂ) ⊗ₜ[ℝ] R.val + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] S.val)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact complexification_eq_parts X.val
  have hfix (Y : l₀ d) : Γ.lie (lift Y) = lift Y := by
    apply Subtype.ext
    change complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ)
      ((1 : ℂ) ⊗ₜ[ℝ] Y.val) = (1 : ℂ) ⊗ₜ[ℝ] Y.val
    rw [complexificationConjugation_tmul, map_one]
  change b (Z.action (j (Γ.lie X)) v) u + b v (Z.action (j X) u) = 0
  let dZ : l d →ₗ[ℂ] Module.End ℂ Z.V :=
    Z.action.toLinearMap.comp j.toLinearMap
  have hΓ : Γ.lie X = lift R - Complex.I • lift S := by
    have hI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
    have he := congrArg (fun Y : l d ↦ Γ.lie Y) hX
    simpa only [map_add, map_smulₛₗ, hfix, hI, neg_smul, ← sub_eq_add_neg] using he
  have hv : dZ (Γ.lie X) v = dZ (lift R) v - Complex.I • dZ (lift S) v := by
    have he := congrArg (fun Y : l d ↦ dZ Y v) hΓ
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using he
  have hu : dZ X u = dZ (lift R) u + Complex.I • dZ (lift S) u := by
    have he := congrArg (fun Y : l d ↦ dZ Y u) hX
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using he
  change b (dZ (Γ.lie X) v) u + b v (dZ X u) = 0
  rw [hv, hu]
  exact skew_sub_add_imaginary b _ _ v _ _ u (ha R (lift R) rfl v u)
    (ha S (lift S) rfl v u)

end ClassicalFPP.SectionFour
