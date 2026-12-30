import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourLemma47RotationPoint
import ClassicalFPP.SectionFourLemma47PlaneInducingWeight

/-! The prescribed plane and line tensors in the enlarged inducing coefficient. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Rot" => Lemma47CompactRotationProduct R j b m

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "Levi" => lemma47SplitLeviPair w
local notation "M" => (originalSymplecticCartanPair m).pairCoordinates
local notation "p" => (lemma47SplitRotationPoint (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "pprobe" => (lemma47PlaneDiagonalProbe (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "plane" => (lemma47SplitInducingPlane (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "line" => (lemma47SplitInducingLine (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "res" => (lemma47SplitResidualModule (n := n) (m := m) (Z := Fin m) (J := J₀)
  I₀ e d hd he (Equiv.refl (Fin m)))
local notation "lines" => (fun {a : ℕ} (A : ℕ) (f : Fin a → Fin j ⊕ Fin b) (T : Representations Levi) ↦
  (List.ofFn (fun i ↦ line A (f i))).foldr Representations.rationalTensorProduct T)
local notation "χ" => (lemma47LowestCompactCharacter (m := m) (j := j) (b := b))

include e d hd he in
private theorem lineTensorEquiv {a : ℕ} (A : ℕ) (s : Fin a → Fin j ⊕ Fin b) (T : Representations Levi) :
    ∃ f : T.V ≃ₗ[ℂ] (lines A s T).V, ∀ (x : Rot) (y : T.V),
      atPoint (p x).ofConv (lines A s T).coaction (f y) =
        (∏ i, (lemma47RotationSign x (s i) : ℂ) ^
          Sum.elim (fun _ ↦ A) (fun _ ↦ A - 1) (s i)) • f (atPoint (p x).ofConv T.coaction y) := by
  let X : Fin a → Representations Levi := fun i ↦ line A (s i)
  let v : ∀ i, (X i).V := fun _ ↦ (1 : ℂ)
  let e₀ : ∀ _ : Fin a, PEmpty → B →ₐ[ℂ] ℂ := fun _ z ↦ z.elim
  let a₀ : ∀ _ : Fin a, PEmpty → ℂ := fun _ z ↦ z.elim
  have hv (i : Fin a) : v i ≠ 0 := (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨f, hf, heval, hsur⟩ := pairTensorFold_prescribedLines (P := Levi) X T v
    hv (fun _ ↦ PEmpty) e₀ a₀
    (fun _ z ↦ z.elim) (fun _ z ↦ z.elim) (fun i {W} _ _ x _ ↦ by
      change ∃ y : W, x = (1 : ℂ) ⊗ₜ[ℂ] y
      exact ⟨TensorProduct.lid ℂ W x, ((TensorProduct.lid ℂ W).symm_apply_apply x).symm⟩)
  let F := LinearEquiv.ofBijective f ⟨hf, fun x ↦
    (hsur x (fun _ z ↦ z.elim)).imp (fun _ h ↦ h.symm)⟩
  refine ⟨F, fun x y ↦ ?_⟩
  exact heval (p x).ofConv _ (fun i ↦
    lemma47RotationPoint_line (n := n) (m := m) e d hd he x A (s i) 1) y

include e d hd he in
private theorem planeTail_probe (A : ℕ) (H : Representations M) (i : Fin R) (z : ℂˣ) :
    atPoint (pprobe i z) (lines A Sum.inl (lines A Sum.inr (res H))).coaction = LinearMap.id := by
  let us := List.ofFn (fun l : Fin b ↦ line A (.inr l))
  let vs := List.ofFn (fun l : Fin j ↦ line A (.inl l))
  have hU : atPoint (pprobe i z) (us.foldr Representations.rationalTensorProduct (res H)).coaction =
      LinearMap.id := by
    refine pairTensorFold_atPoint_eq_id _ us _ ?_ (lemma47PlaneProbe_residual e d hd he H i z)
    intro X hX
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hX
    exact lemma47PlaneProbe_line e d hd he A i z (.inr l)
  refine pairTensorFold_atPoint_eq_id _ vs _ ?_ hU
  intro X hX
  obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hX
  exact lemma47PlaneProbe_line e d hd he A i z (.inl l)

private theorem tensorLines_compose
    {U V W X : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (F₁ : U ≃ₗ[ℂ] V) (F₂ : V ≃ₗ[ℂ] W) (F₃ : W →ₗ[ℂ] X)
    (a₁ a₂ a₃ : ℂ) {u u' : U} {v : V} {w' : W} {x : X}
    (h₃ : x = a₃ • F₃ w') (h₂ : w' = a₂ • F₂ v)
    (h₁ : v = a₁ • F₁ u) (h₀ : u = u') :
    x = (a₃ * (a₂ * a₁)) • F₃ (F₂ (F₁ u')) := by
  rw [h₃, h₂, h₁, h₀, map_smul, map_smul, map_smul, smul_smul, smul_smul, mul_assoc]

include e d hd he in
/-- The vectors of the prescribed least positive degree in every plane
are obtained by tensoring the positive plane vectors and scalar line
vectors with a vector of the original residual representation. -/
theorem lemma47InducingTensorLines (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (H : Representations M) :
    ∃ f : H.V →ₗ[ℂ] (indcoef A k hk H).V, Function.Injective f ∧
      (∀ (x : Rot) (y : H.V),
        atPoint (p x).ofConv (indcoef A k hk H).coaction (f y) =
          ((∏ i, (lemma47RotationParameter x i : ℂ) ^ k i) *
            ((∏ i, (lemma47RotationSign x (.inl i) : ℂ) ^ A) *
              (∏ i, (lemma47RotationSign x (.inr i) : ℂ) ^ (A - 1)))) •
            f (atPoint x.2.2.ofConv H.coaction y)) ∧
      ∀ v : (indcoef A k hk H).V,
        (∀ (i : Fin R) (z : ℂˣ),
          atPoint (pprobe i z) (indcoef A k hk H).coaction v = (z.val ^ k i) • v) →
        ∃ y, v = f y := by
  let L := res H
  let Q := lines A Sum.inr L
  let T := lines A Sum.inl Q
  obtain ⟨fB, hB⟩ := lineTensorEquiv (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he A Sum.inr L
  obtain ⟨fJ, hJ⟩ := lineTensorEquiv (n := n) (m := m) (R := R) (j := j) (b := b) e d hd he A Sum.inl Q
  have hother (i : Fin R) (z : ℂˣ) (l : Fin R) (hl : l ≠ i) :
      atPoint (pprobe i z) (plane k hk l).coaction = LinearMap.id := by
    apply LinearMap.ext
    intro u
    rw [LinearMap.id_apply, lemma47PlaneProbe_factor e d hd he k hk i z l u, if_neg hl,
      planeOrthogonalDiagonalPoint_one, atPoint_convOne]
  let eval : Fin R → ℂˣ → B →ₐ[ℂ] ℂ := fun i z ↦ pprobe i z
  let a : Fin R → ℂˣ → ℂ := fun i z ↦ z.val ^ k i
  let v : planeDiscreteCarrier := planeDiscreteBasis true 0
  have hv : v ≠ 0 := by simp [v, planeDiscreteBasis]
  obtain ⟨f, hf, hF, hS⟩ := pairTensorFold_prescribedLines (P := Levi) (plane k hk) T
    (fun _ ↦ v) (fun _ ↦ hv) (fun _ ↦ ℂˣ) eval a hother (planeTail_probe e d hd he A H)
    (fun i {W} _ _ t ht ↦ by
      apply lemma47_discretePlane_tensor_lowest_line (k i) (hk i) t
      intro z
      have h := ht z
      have hm : atPoint (pprobe i z) (plane k hk i).coaction =
          atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact (k i) (hk i)) := by
        apply LinearMap.ext
        intro y
        let u : planeDiscreteCarrier := y
        have hq : (if i = i then z else 1) = z := if_pos rfl
        exact (lemma47PlaneProbe_factor e d hd he k hk i z i u).trans
          (congrArg (fun x : ℂˣ ↦ atPoint (planeOrthogonalDiagonalPoint x)
            (planeDiscreteRationalCompact (k i) (hk i)) u) hq)
      change TensorProduct.map (atPoint (pprobe i z) (plane k hk i).coaction) LinearMap.id t =
        z.val ^ k i • t at h
      rw [hm] at h
      exact h)
  let F : H.V →ₗ[ℂ] (indcoef A k hk H).V := f.comp (fJ.toLinearMap.comp fB.toLinearMap)
  refine ⟨F, hf.comp (fJ.injective.comp fB.injective), ?_, ?_⟩
  · intro x y
    have hplane (i : Fin R) :
        atPoint (p x).ofConv (plane k hk i).coaction v = a i (lemma47RotationParameter x i) • v := by
      calc
        _ = atPoint (planeOrthogonalDiagonalPoint (lemma47RotationParameter x i))
            (planeDiscreteRationalCompact (k i) (hk i)) v := lemma47RotationPoint_plane e d hd he x k hk i v
        _ = _ := by
          simpa only [v, a, if_true, mul_zero, add_zero] using
            planeDiscreteRationalCompact_diagonal_basis (k i) (hk i) (lemma47RotationParameter x i) true 0
    have h := hF (p x).ofConv (fun i ↦ a i (lemma47RotationParameter x i)) hplane (fJ (fB y))
    exact tensorLines_compose (U := H.V) (V := Q.V) (W := T.V) fB fJ f
      (∏ i : Fin b, (lemma47RotationSign x (.inr i) : ℂ) ^ (A-1))
      (∏ i : Fin j, (lemma47RotationSign x (.inl i) : ℂ) ^ A)
      (∏ i, a i (lemma47RotationParameter x i))
      h (hJ x (fB y)) (hB x y) (lemma47RotationPoint_residual e d hd he x H y)
  · intro z hz
    obtain ⟨t, ht⟩ := hS z hz
    refine ⟨fB.symm (fJ.symm t), ?_⟩
    change z = f (fJ (fB (fB.symm (fJ.symm t))))
    simpa only [LinearEquiv.apply_symm_apply] using ht

end ClassicalFPP.SectionFour
