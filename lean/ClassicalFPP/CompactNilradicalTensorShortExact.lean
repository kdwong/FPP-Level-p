import ClassicalFPP.CompactNilradicalRationalDifferential

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u v

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  {U : Type v} {S : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [TauCeti.Comodule ℂ B U] [AddCommGroup S] [Module ℂ S] [TauCeti.Comodule ℂ B S]

local notation "Pₖ" => Q.compactLieAtLeviGroup hC
local notation "N" => P.k.comap Q.u.incl
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB
local notation "E" => fun Y ↦ Q.compactNilradicalTensorCochainEval hC hB Y S
local notation "C" => fun (Y : Representations Pₖ) n ↦ Cochain N (S ⊗[ℂ] Y.V) n
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "cC" => Representations.tensorCoefficientCochainCoaction (P := Pₖ) hB cN (S := S)
local notation "M" => Representations.tensorCoefficientCochainMap (P := Pₖ) hB cN (S := S)
local notation "ρ" => fun (Y : Representations Pₖ) ↦
  (LinearMap.lTensorHom S).comp (Y.action.comp Q.compactRadicalCompactIncl).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "δ" => fun Y n ↦ differential (ρ Y) b n
local notation "d" => Q.compactNilradicalTensorDifferential hC hB (S := S)
local notation "ExactAt" => Q.CompactNilradicalTensorMultiplicityExact hC hB (S := S)

include hB in
private theorem compactNilradicalTensorCochain_square_zero (Y : Representations.{u} Pₖ)
    (n : ℕ) (p : C Y n) : δ Y (n + 1) (δ Y n p) = 0 := by
  obtain ⟨z, rfl⟩ := (E Y n).surjective p
  have h₁ := LinearMap.congr_fun (Q.compactNilradicalTensorCochainEval_d hC hB Y S n) z
  have h₂ := LinearMap.congr_fun (Q.compactNilradicalTensorCochainEval_d hC hB Y S (n + 1))
    (((J Y).d n).lTensor S z)
  calc
    _ = δ Y (n + 1) (E Y (n + 1) (((J Y).d n).lTensor S z)) :=
      congrArg (δ Y (n + 1)) h₁.symm
    _ = E Y (n + 2) (((J Y).d (n + 1)).lTensor S (((J Y).d n).lTensor S z)) := h₂.symm
    _ = 0 := by
      rw [← LinearMap.lTensor_comp_apply, (J Y).square_zero n,
        LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]

local instance (Y : Representations.{u} Pₖ) (n : ℕ) :
    let _ := cC Y n
    AddCommGroup (Hom ℂ B U (C Y n)) := by
  let _ := cC Y n
  exact Module.addCommMonoidToAddCommGroup ℂ


private theorem compactNilradical_map_cycle
    {Y Z : Representations.{u} (Q.compactLieAtLeviGroup hC)}
    (f : Y ⟶ Z) (n : ℕ) :
    let _ := cC Y n
    let _ := cC Z n
    ∀ z : Hom ℂ B U (C Y n), (∀ u, δ Y n (z u) = 0) →
      ∀ u, δ Z n (((M f n).comp z) u) = 0 := by
  dsimp only
  let _ := cC Y n
  let _ := cC Z n
  intro z hz u
  calc
    _ = M f (n + 1) (δ Y n (z u)) :=
      (Representations.tensorCoefficientCochainMap_d hB cN (S := S) Q.compactRadicalCompactIncl f n (z u)).symm
    _ = 0 := (congrArg (M f (n + 1)) (hz u)).trans (M f (n + 1)).map_zero

private theorem compactNilradical_lift_kernel_cycle
    {X Y Z : Representations.{u} (Q.compactLieAtLeviGroup hC)}
    (hred : IsLinearlyReductive.{u} B) (f : X ⟶ Y) (q : Y ⟶ Z)
    (hi : Function.Injective (Representations.linearMap (P := Pₖ) f)) (hq : Function.Surjective (Representations.linearMap (P := Pₖ) q))
    (hex : Function.Exact (Representations.linearMap (P := Pₖ) f) (Representations.linearMap (P := Pₖ) q)) (n : ℕ) :
    let _ := cC X n
    let _ := cC Y n
    let _ := cC Z n
    ∀ z : Hom ℂ B U (C Y n), (∀ u, δ Y n (z u) = 0) → (M q n).comp z = 0 →
      ∃ a : Hom ℂ B U (C X n), (M f n).comp a = z ∧ ∀ u, δ X n (a u) = 0 := by
  dsimp only
  let _ := cC X n
  let _ := cC Y n
  let _ := cC Z n
  intro z hz hqz
  obtain ⟨a, ha⟩ := exists_factor_through_exact hred (M f n) (M q n)
    (Representations.tensorCoefficientCochainMap_exact hB cN (S := S) f q hi hq hex n) z hqz
  have hj := Representations.tensorCoefficientCochainMap_injective hB cN (S := S) f hi (n + 1)
  refine ⟨a, ha, fun u ↦ hj ?_⟩

  calc
    M f (n + 1) (δ X n (a u)) = δ Y n (((M f n).comp a) u) :=
      Representations.tensorCoefficientCochainMap_d hB cN (S := S) Q.compactRadicalCompactIncl f n (a u)
    _ = 0 := (congrArg (δ Y n) (DFunLike.congr_fun ha u)).trans (hz u)
    _ = M f (n + 1) 0 := (M f (n + 1)).map_zero.symm

set_option maxHeartbeats 2300000 in
/-- Exactness of the compact nilradical multiplicity complexes at the ends
of a short exact tensor coefficient sequence implies exactness in the middle. -/
theorem compactNilradicalTensorMultiplicityExact_of_shortExact
    {X Y Z : Representations.{u} (Q.compactLieAtLeviGroup hC)}
    (hred : IsLinearlyReductive.{u} B) (f : X ⟶ Y) (q : Y ⟶ Z)
    (hi : Function.Injective (Representations.linearMap (P := Pₖ) f)) (hq : Function.Surjective (Representations.linearMap (P := Pₖ) q))
    (hex : Function.Exact (Representations.linearMap (P := Pₖ) f) (Representations.linearMap (P := Pₖ) q))
    (n : ℕ) (hx : ExactAt X U n) (hz : ExactAt Z U n) : ExactAt Y U n := by
  cases n with
  | zero =>
    dsimp only [CompactNilradicalTensorMultiplicityExact] at hx hz ⊢
    let _ := cC X 0
    let _ := cC Y 0
    let _ := cC Z 0
    intro y hy
    have hq0 := hz ((M q 0).comp y) (Q.compactNilradical_map_cycle hC hB (S := S) q 0 y hy)
    obtain ⟨a, ha, ha'⟩ := Q.compactNilradical_lift_kernel_cycle hC hB (S := S) hred f q hi hq hex 0 y hy hq0
    rw [hx a ha', Hom.comp_zero] at ha
    exact ha.symm
  | succ m =>
    dsimp only [CompactNilradicalTensorMultiplicityExact] at hx hz ⊢
    let _ := cC X m
    let _ := cC Y m
    let _ := cC Z m
    let _ := cC X (m + 1)
    let _ := cC Y (m + 1)
    let _ := cC Z (m + 1)
    intro y hy
    obtain ⟨p, hp⟩ := hz ((M q (m + 1)).comp y)
      (Q.compactNilradical_map_cycle hC hB (S := S) q (m + 1) y hy)
    obtain ⟨p', hp'⟩ := postcompose_surjective hred (M q m)
      (Representations.tensorCoefficientCochainMap_surjective hB cN (S := S) q hq m) p
    let z := y - (d Y m).comp p'
    have hz_apply (u : U) : z u = y u - δ Y m (p' u) := by
      apply eq_sub_iff_add_eq.mpr
      change z u + ((d Y m).comp p') u = y u
      rw [← Hom.add_apply]
      exact DFunLike.congr_fun (sub_add_cancel y ((d Y m).comp p')) u
    have hz' (u : U) : δ Y (m + 1) (z u) = 0 := by
      rw [hz_apply]
      rw [map_sub, hy u, Q.compactNilradicalTensorCochain_square_zero hC hB Y, sub_zero]
    have hqz : (M q (m + 1)).comp z = 0 := by
      apply Hom.ext
      intro u
      change M q (m + 1) (z u) = (0 : Hom ℂ B U (C Z (m + 1))) u
      rw [hz_apply, Hom.zero_apply]
      have hpu : M q m (p' u) = p u := DFunLike.congr_fun hp' u
      change (M q (m + 1)).toLinearMap (y u - δ Y m (p' u)) = 0
      rw [map_sub]
      apply sub_eq_zero.mpr
      exact (hp u).symm.trans ((congrArg (δ Z m) hpu.symm).trans
        (Representations.tensorCoefficientCochainMap_d hB cN (S := S) Q.compactRadicalCompactIncl q m (p' u)).symm)
    obtain ⟨a, ha, ha'⟩ :=
      Q.compactNilradical_lift_kernel_cycle hC hB (S := S) hred f q hi hq hex (m + 1) z hz' hqz
    obtain ⟨v, hv⟩ := hx a ha'
    refine ⟨p' + (M f m).comp v, fun u ↦ ?_⟩
    change δ Y m (p' u + M f m (v u)) = y u
    rw [map_add, ← Representations.tensorCoefficientCochainMap_d hB cN (S := S)
      Q.compactRadicalCompactIncl f m (v u), hv u]
    have hu : M f (m + 1) (a u) = z u := DFunLike.congr_fun ha u
    rw [hu, hz_apply]
    abel

end ClassicalFPP.ProperThetaStableParabolic

#print axioms ClassicalFPP.ProperThetaStableParabolic.compactNilradicalTensorMultiplicityExact_of_shortExact
