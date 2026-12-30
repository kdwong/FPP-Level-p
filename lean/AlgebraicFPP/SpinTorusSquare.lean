import ClassicalFPP.SectionSevenSpinTorus

/-! The squaring map on a diagonal torus. A morphism which kills
each coordinate half-turn factors uniquely through this map. -/

noncomputable section
open LieAlgebra Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 2200
set_option quotPrecheck false

namespace ClassicalFPP.SectionSeven

open private ClassicalFPP.diagonalCoefficient ClassicalFPP.diagonalCoefficient_monomial
  from ClassicalFPP.DiagonalLaurentWeights

variable {I : Type}
local notation "T" => DiagonalLaurentCoordinate I
local notation "coeff" => ClassicalFPP.diagonalCoefficient

def twice (I : Type) : (I → ℤ) →+ (I → ℤ) :=
  AddMonoidHom.id _ + AddMonoidHom.id _

theorem twice_injective (I : Type) : Function.Injective (twice I) := by
  intro x y h
  funext i
  have hh : x i + x i = y i + y i := congrFun h i
  omega

def torusSquare (I : Type) : DiagonalLaurentCoordinate I →ₐc[ℂ] DiagonalLaurentCoordinate I :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ (twice I)

theorem torusSquare_injective (I : Type) : Function.Injective (torusSquare I) :=
  AddMonoidAlgebra.mapDomain_injective (twice_injective I)

theorem torusSquare_tangent (i : I) :
    coordinateTangentMap (torusSquare I) (diagonalLaurentTangent i) =
      (2 : ℂ) • diagonalLaurentTangent i := by
  apply tangentFunctional_injective
  have h₂ : tangentFunctional (T) ((2 : ℂ) • diagonalLaurentTangent i) =
      (2 : ℂ) • tangentFunctional (T) (diagonalLaurentTangent i) := by
    apply LinearMap.ext
    intro x
    exact map_smul (Coalgebra.counit : T →ₗ[ℂ] ℂ) (2 : ℂ) ((diagonalLaurentTangent i).val x)
  rw [coordinateTangentMap_functional,h₂,diagonalLaurentTangent_functional]
  apply LinearMap.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single α z =>
    have h : (AddMonoidAlgebra.single α z : T) = z • diagonalLaurentMonomial α := by
      simp [AddMonoidAlgebra.smul_single]
    rw [h, map_smul, map_smul]
    congr 1
    change diagonalLaurentExponent i (torusSquare I (diagonalLaurentMonomial α)) =
      (2 : ℂ) * diagonalLaurentExponent i (diagonalLaurentMonomial α)
    have hh : torusSquare I (diagonalLaurentMonomial α) =
        diagonalLaurentMonomial (twice I α) :=
      AddMonoidAlgebra.mapDomainBialgHom_single (R := ℂ) (twice I) α 1
    rw [hh,diagonalLaurentExponent_monomial,diagonalLaurentExponent_monomial]
    change ((α i + α i : ℤ) : ℂ) = _
    rw [Int.cast_add,two_mul]

private theorem coefficient_component (f : T →ₗ[ℂ] ℂ) (β : I → ℤ) (x : T) :
    coeff β (LinearMap.tensorComponent f (Coalgebra.comul x)) =
      f (diagonalLaurentMonomial β) * coeff β x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,mul_add]
  | single α z =>
    have hm : (AddMonoidAlgebra.single α z : T) = z • diagonalLaurentMonomial α := by
      simp [AddMonoidAlgebra.smul_single]
    have hΔ : Coalgebra.comul (R := ℂ) (diagonalLaurentMonomial α) =
        diagonalLaurentMonomial α ⊗ₜ[ℂ] diagonalLaurentMonomial α :=
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) α).comul_eq_tmul_self
    rw [hm]
    simp only [map_smul,hΔ,LinearMap.tensorComponent_tmul,
      ClassicalFPP.diagonalCoefficient_monomial,smul_eq_mul]
    by_cases h : α = β
    · subst α
      simp [mul_comm]
    simp [h]

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  (φ : A →ₐc[ℂ] DiagonalLaurentCoordinate I)
  (hφ : ∀ i : I, (halfTurn i).comp φ.toAlgHom = Bialgebra.counitAlgHom ℂ A)

include hφ in
private theorem even_coefficient (x : A) (β : I → ℤ) (hn : coeff β (φ x) ≠ 0) (i : I) :
    Even (β i) := by
  have he : (halfTurn i).toLinearMap.comp (φ : A →ₗ[ℂ] T) =
      (Coalgebra.counit (R := ℂ) : A →ₗ[ℂ] ℂ) :=
    by
      apply LinearMap.ext
      intro a
      exact AlgHom.congr_fun (hφ i) a
  have hc : (Coalgebra.counit (R := ℂ)).comp (φ : A →ₗ[ℂ] T) =
      (Coalgebra.counit (R := ℂ) : A →ₗ[ℂ] ℂ) :=
    by
      apply LinearMap.ext
      intro a
      exact CoalgHomClass.counit_comp_apply φ a
  have h : LinearMap.tensorComponent (halfTurn i).toLinearMap (Coalgebra.comul (φ x)) =
      LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (Coalgebra.comul (φ x)) := by
    rw [← CoalgHomClass.map_comp_comul_apply φ, LinearMap.tensorComponent_map,
      LinearMap.tensorComponent_map, he, hc]
  have ha := congrArg (coeff β) h
  rw [coefficient_component,coefficient_component,
    (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) β).counit_eq_one] at ha
  have hβ : halfTurn i (diagonalLaurentMonomial β) = 1 := mul_right_cancel₀ hn ha
  rw [halfTurn_monomial] at hβ
  by_contra h
  rw [(Int.not_even_iff_odd.mp h).neg_one_zpow] at hβ
  norm_num at hβ

include hφ in
theorem range_torusSquare (x : A) : ∃ y, torusSquare I y = φ x := by
  have hs : ↑(φ x).coeff.support ⊆ Set.range (twice I) := by
    intro β hβ
    have hn : coeff β (φ x) ≠ 0 := Finsupp.mem_support_iff.mp hβ
    choose m hm using even_coefficient φ hφ x β hn
    exact ⟨m,funext fun i ↦ (hm i).symm⟩
  exact ⟨_, AddMonoidAlgebra.mapDomain_comapDomain (x := φ x) (f := twice I) hs (twice_injective I)⟩

end ClassicalFPP.SectionSeven
