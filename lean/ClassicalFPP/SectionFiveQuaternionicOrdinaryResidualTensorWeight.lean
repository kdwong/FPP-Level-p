import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullCharacterLift
import ClassicalFPP.SectionFiveQuaternionicSharedTensorWeight

/-! The independent residual torus gives the actual complementary compact weights. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable (s m : ℕ)
local notation "C₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "C₂" => quaternionicCompactCoordinateAlgebra s
local notation "A" => ℂ ⊗[ℝ] (C₁ ⊗[ℝ] C₂)
local notation "T" => DiagonalLaurentCoordinate (Fin (s + m))
local notation "φ" => quaternionicResidualOrdinaryFullDiagonalCoordinate s m
local notation "i₁" => productCoordinateInl C₁ C₂
local notation "i₂" => productCoordinateInr C₁ C₂
local notation "q₁" => quaternionicCompactDiagonalCoordinate (s + m)
local notation "q₂" => quaternionicCompactDiagonalCoordinate s
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : HopfAlgebra ℂ A := inferInstance

private def frontExtension : DiagonalLaurentCoordinate (Fin s) →ₐc[ℂ] T :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ
    { toFun := fun β j ↦ Sum.elim β (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j)
      map_zero' := by ext j; cases finSumFinEquiv.symm j <;> rfl
      map_add' β γ := by
        funext j
        change Sum.elim (β + γ) (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j) =
          Sum.elim β (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j) +
            Sum.elim γ (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j)
        cases finSumFinEquiv.symm j <;> rfl }

private theorem fullDiagonal_left : (φ).comp (i₁) = q₁ := by
  apply BialgHom.ext
  intro x
  change (φ) ((i₁) x) = (q₁) x
  calc
    _ = (φ) (productCoordinateTensorEquiv C₁ C₂ (x ⊗ₜ[ℂ] 1)) :=
      congrArg (φ) (productCoordinateTensorEquiv_inl C₁ C₂ x).symm
    _ = (q₁) x * ((frontExtension s m).comp (q₂)) 1 :=
      productCoordinateLift_tmul C₁ C₂ (q₁) ((frontExtension s m).comp (q₂)) x 1
    _ = _ := by rw [map_one, mul_one]

private theorem fullDiagonal_right (x : ℂ ⊗[ℝ] C₂) :
    (φ) ((i₂) x) = frontExtension s m ((q₂) x) := by
  calc
    _ = (φ) (productCoordinateTensorEquiv C₁ C₂ (1 ⊗ₜ[ℂ] x)) :=
      congrArg (φ) (productCoordinateTensorEquiv_inr C₁ C₂ x).symm
    _ = (q₁) 1 * frontExtension s m ((q₂) x) :=
      productCoordinateLift_tmul C₁ C₂ (q₁) ((frontExtension s m).comp (q₂)) 1 x
    _ = _ := by rw [map_one, one_mul]

private theorem fullDiagonal_residual_left (j : Fin m) :
    quaternionicCompactDefiningLieEquiv (s + m)
      (coordinateTangentMap (i₁) (coordinateTangentMap (φ) (diagonalLaurentTangent (j.natAdd s)))) =
        (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val := by
  have hc := LieHom.congr_fun (coordinateTangentMap_comp (i₁) (φ))
    (diagonalLaurentTangent (j.natAdd s))
  rw [fullDiagonal_left] at hc
  exact (congrArg (quaternionicCompactDefiningLieEquiv (s + m)) hc.symm).trans
    (quaternionicCompactDiagonalCoordinate_tangent (s + m) (j.natAdd s))

private theorem fullDiagonal_residual_right (j : Fin m) :
    coordinateTangentMap (i₂) (coordinateTangentMap (φ) (diagonalLaurentTangent (j.natAdd s))) = 0 := by
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional, coordinateTangentMap_functional,
    diagonalLaurentTangent_functional]
  apply LinearMap.ext
  intro a
  change diagonalLaurentExponent (j.natAdd s) ((φ) ((i₂) a)) =
    tangentFunctional (ℂ ⊗[ℝ] C₂) 0 a
  rw [fullDiagonal_right]
  have hz : tangentFunctional (ℂ ⊗[ℝ] C₂) 0 a = 0 := by simp [tangentFunctional]
  rw [hz]
  generalize (q₂) a = x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single β c =>
    have he : frontExtension s m (AddMonoidAlgebra.single β c) =
        AddMonoidAlgebra.single
          (fun i ↦ Sum.elim β (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm i)) c := by
      simp [frontExtension]
    rw [he, diagonalLaurentExponent_single]
    simp

attribute [local irreducible] quaternionicResidualOrdinaryFullDiagonalCoordinate
variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The full inducing torus differentiates on a residual coordinate to
the corresponding positive compact Cartan operator; its negative-factor
differential is zero. Both identities follow from the original torus. -/
theorem quaternionicFullSharedTensor_residual_action
    (c₁ : RationalRepresentation C₁ U) (c₂ : RationalRepresentation C₂ V)
    (j : Fin m) (w : U ⊗[ℂ] V) :
    letI : TauCeti.Comodule ℂ A (U ⊗[ℂ] V) := productRationalTensor c₁ c₂
    lieAction (U ⊗[ℂ] V) (coordinateTangentMap (φ) (diagonalLaurentTangent (j.natAdd s))) w =
      TensorProduct.map (quaternionicCompactMatrixAction (s + m) c₁
        (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) LinearMap.id w := by
  letI := c₁
  letI := c₂
  letI : TauCeti.Comodule ℂ A (U ⊗[ℂ] V) := productRationalTensor c₁ c₂
  have hl := congrArg (quaternionicCompactDefiningLieEquiv (s + m)).symm
    (fullDiagonal_residual_left s m j)
  simp only [LieEquiv.symm_apply_apply] at hl
  have hr := fullDiagonal_residual_right s m j
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v =>
    let D : AlgebraicGroupLieAlgebra ℂ A :=
      coordinateTangentMap (φ) (diagonalLaurentTangent (j.natAdd s))
    have h : lieAction (U ⊗[ℂ] V) D (u ⊗ₜ[ℂ] v) =
        lieAction U (coordinateTangentMap (i₁) D) u ⊗ₜ[ℂ] v +
          u ⊗ₜ[ℂ] lieAction V (coordinateTangentMap (i₂) D) v :=
      SectionFour.productRationalTensor_tangent
        (A₁ := C₁) (A₂ := C₂) (U := U) (V := V) c₁ c₂ D u v
    have hleft : lieAction U (coordinateTangentMap (i₁) D) u =
        quaternionicCompactMatrixAction (s + m) c₁
          (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val u :=
      congrArg (fun E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] C₁) ↦ lieAction U E u) hl
    have hzero : lieAction V (0 : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] C₂)) v = 0 :=
      (congrArg (fun op : Module.End ℂ V ↦ op v) (lieAction V).map_zero).trans
        (LinearMap.zero_apply v)
    have hright : lieAction V (coordinateTangentMap (i₂) D) v = 0 :=
      (congrArg (fun E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] C₂) ↦ lieAction V E v) hr).trans hzero
    exact h.trans ((congrArg₂ (fun a b : U ⊗[ℂ] V ↦ a + b)
      (congrArg (fun x : U ↦ x ⊗ₜ[ℂ] v) hleft)
      (congrArg (fun y : V ↦ u ⊗ₜ[ℂ] y) hright)).trans
        (by simp only [TensorProduct.tmul_zero, add_zero, TensorProduct.map_tmul, LinearMap.id_apply]))

/-- An integral full torus character has its prescribed residual
eigenvalues for the original positive compact factor. -/
theorem quaternionicFullSharedTensor_character_residual
    (c₁ : RationalRepresentation C₁ U) (c₂ : RationalRepresentation C₂ V)
    (β : Fin (s + m) → ℤ) (w : U ⊗[ℂ] V)
    (h : let c := corestrictRationalComodule (φ).toCoalgHom (productRationalTensor c₁ c₂)
      ∀ t : Fin (s + m) → ℂˣ, atPoint (SectionFour.diagonalLaurentEvaluation (s + m) t) c w =
        (∏ i, (((t i) ^ β i : ℂˣ) : ℂ)) • w) (j : Fin m) :
    TensorProduct.map (quaternionicCompactMatrixAction (s + m) c₁
      (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) LinearMap.id w =
        (β (j.natAdd s) : ℂ) • w := by
  let c := productRationalTensor c₁ c₂
  letI := c
  let t := corestrictRationalComodule (φ).toCoalgHom c
  have hd : t.coact w = w ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
    apply diagonalLaurent_coact_of_separating_eigenvalues t
      (fun z : Fin (s + m) → ℂˣ ↦ (SectionFour.diagonalLaurentEvaluation (s + m) z).toLinearMap)
    · exact SectionFour.diagonalLaurentEvaluation_separates_monomials (s + m)
    · intro z
      change atPoint (SectionFour.diagonalLaurentEvaluation (s + m) z) t w =
        SectionFour.diagonalLaurentEvaluation (s + m) z (diagonalLaurentMonomial β) • w
      rw [SectionFour.diagonalLaurentEvaluation_monomial]
      exact h z
  have he : lieAction (U ⊗[ℂ] V)
      (coordinateTangentMap (φ) (diagonalLaurentTangent (j.natAdd s))) w =
        (β (j.natAdd s) : ℂ) • w := by
    refine (SectionFour.transportedRationalCoaction_tangent c (φ)
      (diagonalLaurentTangent (j.natAdd s)) w).symm.trans ?_
    change LinearMap.tensorComponent (tangentFunctional T (diagonalLaurentTangent (j.natAdd s)))
      (t.coact w) = _
    rw [diagonalLaurentTangent_functional, hd, LinearMap.tensorComponent_tmul,
      diagonalLaurentExponent_monomial]
  exact (quaternionicFullSharedTensor_residual_action s m c₁ c₂ j w).symm.trans he

end ClassicalFPP.SectionFive
