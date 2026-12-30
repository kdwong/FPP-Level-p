import ClassicalFPP.SectionFiveQuaternionicOrdinaryCharacterLift
import ClassicalFPP.DiagonalLaurentRestrictedCharacterLift

/-! Lifting the original inducing character with its independent residual torus. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)

private def frontCharacterExtension :
    DiagonalLaurentCoordinate (Fin s) →ₐc[ℂ] DiagonalLaurentCoordinate (Fin (s + m)) :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ
    { toFun := fun β j ↦ Sum.elim β (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j)
      map_zero' := by ext j; cases finSumFinEquiv.symm j <;> rfl
      map_add' β γ := by
        funext j
        change Sum.elim (β + γ) (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j) =
          Sum.elim β (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j) +
            Sum.elim γ (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j)
        cases finSumFinEquiv.symm j <;> rfl }

private theorem frontCharacterExtension_evaluation (t : Fin (s + m) → ℂˣ) :
    (SectionFour.diagonalLaurentEvaluation (s + m) t).comp
        (frontCharacterExtension s m).toAlgHom =
      SectionFour.diagonalLaurentEvaluation s (fun i ↦ t (i.castAdd m)) := by
  apply AlgHom.ext
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single β c =>
    have hm : frontCharacterExtension s m (AddMonoidAlgebra.single β c) =
        AddMonoidAlgebra.single
          (fun j ↦ Sum.elim β (fun _ : Fin m ↦ 0) (finSumFinEquiv.symm j)) c := by
      simp [frontCharacterExtension]
    have hs {r : ℕ} (γ : Fin r → ℤ) :
        (AddMonoidAlgebra.single γ c : DiagonalLaurentCoordinate (Fin r)) =
          c • diagonalLaurentMonomial γ := by simp [AddMonoidAlgebra.smul_single]
    change SectionFour.diagonalLaurentEvaluation (s + m) t
      (frontCharacterExtension s m (AddMonoidAlgebra.single β c)) = _
    rw [hm]
    simp only [hs, map_smul, SectionFour.diagonalLaurentEvaluation_monomial]
    rw [Fin.prod_univ_add]
    simp

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : HopfAlgebra ℂ A := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The full inducing torus restricts the positive compact Cartan freely
and repeats its first coordinates in the negative compact factor. -/
def quaternionicResidualOrdinaryFullDiagonalCoordinate :
    A →ₐc[ℂ] DiagonalLaurentCoordinate (Fin (s + m)) :=
  productCoordinateLift A₁ A₂ (quaternionicCompactDiagonalCoordinate (s + m))
    ((frontCharacterExtension s m).comp (quaternionicCompactDiagonalCoordinate s))

/-- Every point of the rational torus restriction is the original inducing
point, with all residual coordinates retained. -/
theorem quaternionicResidualOrdinaryFullDiagonalCoordinate_point (t : Fin (s + m) → ℂˣ) :
    (SectionFour.diagonalLaurentEvaluation (s + m) t).comp
        (quaternionicResidualOrdinaryFullDiagonalCoordinate s m).toAlgHom =
      (quaternionicResidualOrdinaryDiagonalPoint s m
        (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom := by
  let p := (quaternionicResidualOrdinaryDiagonalPoint s m
    (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom
  have hsplit : (fun j ↦ Sum.elim (fun i ↦ t (i.castAdd m))
      (fun j ↦ t (j.natAdd s)) (finSumFinEquiv.symm j)) = t := by
    funext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp
  have hl (x : ℂ ⊗[ℝ] A₁) : p (productCoordinateInl A₁ A₂ x) =
      quaternionicCompactDiagonalPoint (s + m) t x := by
    have h := AlgHom.congr_fun (quaternionicResidualOrdinaryDiagonalPoint_left s m
      (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))) x
    change p (productCoordinateInl A₁ A₂ x) =
      quaternionicCompactDiagonalPoint (s + m)
        (fun j ↦ Sum.elim (fun i ↦ t (i.castAdd m))
          (fun j ↦ t (j.natAdd s)) (finSumFinEquiv.symm j)) x at h
    rw [hsplit] at h
    exact h
  have hr (y : ℂ ⊗[ℝ] A₂) : p (productCoordinateInr A₁ A₂ y) =
      quaternionicCompactDiagonalPoint s (fun i ↦ t (i.castAdd m)) y :=
    AlgHom.congr_fun (quaternionicResidualOrdinaryDiagonalPoint_right s m
      (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))) y
  apply AlgHom.ext
  intro a
  obtain ⟨u, rfl⟩ := (productCoordinateTensorEquiv A₁ A₂).surjective a
  let q : A →ₐ[ℂ] ℂ := (SectionFour.diagonalLaurentEvaluation (s + m) t).comp
    (quaternionicResidualOrdinaryFullDiagonalCoordinate s m).toAlgHom
  change q (productCoordinateTensorEquiv A₁ A₂ u) = p (productCoordinateTensorEquiv A₁ A₂ u)
  induction u using TensorProduct.induction_on with
  | zero =>
    calc
      q (productCoordinateTensorEquiv A₁ A₂ 0) = q 0 :=
        congrArg q (productCoordinateTensorEquiv A₁ A₂).toLinearMap.map_zero
      _ = 0 := q.toRingHom.map_zero'
      _ = p 0 := p.toRingHom.map_zero'.symm
      _ = p (productCoordinateTensorEquiv A₁ A₂ 0) :=
        (congrArg p (productCoordinateTensorEquiv A₁ A₂).toLinearMap.map_zero).symm
  | add u v hu hv =>
    calc
      q (productCoordinateTensorEquiv A₁ A₂ (u + v)) =
          q (productCoordinateTensorEquiv A₁ A₂ u + productCoordinateTensorEquiv A₁ A₂ v) :=
        congrArg q ((productCoordinateTensorEquiv A₁ A₂).toLinearMap.map_add u v)
      _ = q (productCoordinateTensorEquiv A₁ A₂ u) + q (productCoordinateTensorEquiv A₁ A₂ v) :=
        q.toRingHom.map_add' _ _
      _ = p (productCoordinateTensorEquiv A₁ A₂ u) + p (productCoordinateTensorEquiv A₁ A₂ v) :=
        congrArg₂ (fun x y : ℂ ↦ x + y) hu hv
      _ = p (productCoordinateTensorEquiv A₁ A₂ (u + v)) :=
        (p.toRingHom.map_add' _ _).symm.trans
          (congrArg p ((productCoordinateTensorEquiv A₁ A₂).toLinearMap.map_add u v).symm)
  | tmul x y =>
    change SectionFour.diagonalLaurentEvaluation (s + m) t
      (productCoordinateLift A₁ A₂ (quaternionicCompactDiagonalCoordinate (s + m))
        ((frontCharacterExtension s m).comp (quaternionicCompactDiagonalCoordinate s))
        (productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] y))) =
      p (productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] y))
    rw [productCoordinateLift_tmul, map_mul, productCoordinateTensorEquiv_tmul, map_mul, hl, hr]
    exact congrArg₂ (fun u v : ℂ ↦ u * v) rfl
      (AlgHom.congr_fun (frontCharacterExtension_evaluation s m t)
        (quaternionicCompactDiagonalCoordinate s y))

attribute [local irreducible] quaternionicResidualOrdinaryFullDiagonalCoordinate

/-- Every nonzero original Frobenius map lifts the actual highest tensor
to a nonzero vector of the original compact type with the full inducing
character. In particular, every independent residual torus acts trivially
on this vector. The preimage and its character are constructed. -/
theorem quaternionicResidualOrdinaryHom_lift_full_highest_character
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) (lam : Weight s) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      ∃ v : Fin δ.dim → ℂ, v ≠ 0 ∧
        f.toLinearMap v = (quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam).symm
          (quaternionicResidualCoefficientHighest lam) ∧
        ∀ t : Fin (s + m) → ℂˣ,
          atPoint ((quaternionicResidualOrdinaryDiagonalPoint s m
            (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom)
            δ.action v = (∏ i : Fin s, (t (i.castAdd m) : ℂ) ^ lam i) • v := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f hf
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
  let y := C.symm (quaternionicResidualCoefficientHighest lam)
  have hy : y ≠ 0 := by
    intro hz
    apply quaternionicResidualCoefficientHighest_ne_zero lam
    exact (C.apply_symm_apply _).symm.trans ((congrArg C hz).trans C.map_zero)
  have hsurj : Function.Surjective f.toLinearMap :=
    quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective s m lam
      (corestrictRationalComodule (r).toCoalgHom δ.action) f hf
  exact diagonalLaurent_lift_restricted_character (s + m) (r)
    (quaternionicResidualOrdinaryFullDiagonalCoordinate s m)
    (fun t : Fin (s + m) → ℂˣ ↦ quaternionicResidualOrdinaryDiagonalPoint s m
      (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s)))
    (quaternionicResidualOrdinaryFullDiagonalCoordinate_point s m)
    δ.action (Z lam).coaction f hsurj
    (fun t : Fin (s + m) → ℂˣ ↦ ∏ i : Fin s, (t (i.castAdd m) : ℂ) ^ lam i)
    y hy (fun t ↦ quaternionicResidualOrdinaryHighest_diagonal s m lam
      (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s)))

end ClassicalFPP.SectionFive
