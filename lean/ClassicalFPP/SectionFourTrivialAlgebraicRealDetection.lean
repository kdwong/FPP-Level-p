import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionFourTrivialPrescribedAmbient

noncomputable section

set_option quotPrecheck false

open Representation
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionThree

universe uK ug uF uU uV uW

/-- A nonzero action on a compact constituent of a complex tensor product
gives a nonzero matrix coefficient for a single real Lie algebra element.
The passage to real vectors uses only complexification and the positive
form on the fixed compact representation. -/
theorem exists_real_coefficient_of_complex_action
    {K : Type uK} {g : Type ug} {F : Type uF} {U : Type uU}
    {V : Type uV} {W : Type uW} [Group K]
    [AddCommGroup g] [Module ℝ g]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (μ : Representation ℂ K U) (τ : Representation ℂ K F) [IsIrreducible τ]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    (β : Representation ℂ K W) (j : μ.IntertwiningMap ρ)
    (D : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ V) (J : W →ₗ[ℂ] ℂ ⊗[ℝ] g)
    (T : (μ.tprod β).IntertwiningMap ρ)
    (hT : ∀ u w, T (u ⊗ₜ[ℂ] w) = D (J w) (j u))
    (f : τ.IntertwiningMap (μ.tprod β)) (x : F) (hx : T (f x) ≠ 0)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : H.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < (H x x).re)
    (hK : ∀ k x y, H (ρ k x) (ρ k y) = H x y)
    (b : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (hbpos : ∀ x, x ≠ 0 → 0 < (b x x).re)
    (hbK : ∀ k x y, b (τ k x) (τ k y) = b x y) :
    ∃ (Y : g) (u : isotypic μ ρ) (v : isotypic τ ρ),
      H v.val (D ((1 : ℂ) ⊗ₜ[ℝ] Y) u.val) ≠ 0 := by
  obtain ⟨P, hP, horth⟩ := exists_hermitian_isotypic_projection τ ρ b hb hbpos hbK
  have hReal : ∃ Y u, P (D ((1 : ℂ) ⊗ₜ[ℝ] Y) (j u)) ≠ 0 := by
    by_contra! h
    have hComplex (X : ℂ ⊗[ℝ] g) (u : U) : P (D X (j u)) = 0 := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc, add_zero]
      | tmul c Y =>
        rw [show c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        simp only [map_smul, LinearMap.smul_apply, h Y u, smul_zero]
    have hzero (z : U ⊗[ℂ] W) : P (T z) = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp only [map_add, ha, hc, add_zero]
      | tmul u w => rw [hT, hComplex]
    have hmem : T (f x) ∈ isotypic τ ρ :=
      ⟨(T.comp f) ⊗ₜ[ℂ] x, rfl⟩
    exact hx (congrArg Subtype.val ((hP ⟨T (f x), hmem⟩).symm.trans (hzero (f x))))
  obtain ⟨Y, u, hu⟩ := hReal
  let z := D ((1 : ℂ) ⊗ₜ[ℝ] Y) (j u)
  let v := P z
  have hcoeff : H v.val z = H v.val v.val := by
    have he := horth H hH hK v.val z
    rw [hP v] at he
    exact he
  have hv : v.val ≠ 0 := fun h ↦ hu (Subtype.ext h)
  refine ⟨Y, ⟨j u, ⟨j ⊗ₜ[ℂ] u, rfl⟩⟩, v, ?_⟩
  change H v.val z ≠ 0
  rw [hcoeff]
  exact fun h ↦ (ne_of_gt (hpos v.val hv)) (congrArg Complex.re h)

end ClassicalFPP.SectionThree

open LieAlgebra WithConv Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.SectionFour

private local instance detectionRealKilling (n : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance detectionComplexKilling (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}

local notation "P" => originalSymplecticCartanPair n
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] C
private local instance detectionFlat (n : ℕ) :
    Module.Flat ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) :=
  @Module.Flat.of_free ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) _ _ _
    (Module.Free.of_divisionRing ℂ _)

local notation "B" => symmetricMatrices (Fin n)
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "ε" => complexPointHom C
local notation:max "Vec" δ:arg => (Fin (δ).dim → ℂ)
local notation "upper" => (originalNativeSymplecticMatrixCoordinates n).lie.symm.toLinearMap.comp symplecticUpper
local notation:max "κ" c:arg => ((pointRepresentation c).comp ε)

private theorem original_upper_moving_map_covariant
    (k : WithConv (A →ₐ[ℂ] ℂ)) (x : B) :
    atPoint k.ofConv (P).adjoint (upper x) =
      upper (atPoint k.ofConv (lemma47SymmetricSquare n) x) := by
  let D := originalNativeCompactWeightData n
  let C₁ := originalNativeSymplecticMatrixCoordinates n
  letI := (P).adjoint
  have hinc := atPoint_natural k.ofConv D.noncompact.subtype.toLinearMap
    D.noncompact.subtype.map_coact (symplecticNativeUpper C₁ D x)
  have h := congrArg (fun v : D.noncompact ↦ v.val) (symplecticNativeUpper_atPoint C₁ D k x)
  have hsquare := lemma47SymmetricSquare_atPoint n k x
  exact hinc.trans (h.trans (congrArg (fun v : B ↦ upper v) hsquare.symm))

set_option maxHeartbeats 350000 in
/-- The detected upper compact constituent yields the real matrix
coefficient of the moving action on the prescribed standard module. -/
theorem plateauTrivialLine_real_detection_of_affine_action
    (Y₀ Y₁ : Representations (P).pairCoordinates)
    (F : Y₀.V ≃ₗ[ℂ] Y₁.V)
    (D : g →ₗ[ℂ] Module.End ℂ Y₀.V)
    (hAction : ∀ X x, Y₁.action X (F x) = F (Y₀.action X x + D X x))
    (hcov : ∀ k : WithConv (A →ₐ[ℂ] ℂ), ∀ X x,
      atPoint k.ofConv Y₀.coaction (D X x) =
        D (atPoint k.ofConv (P).adjoint X) (atPoint k.ofConv Y₀.coaction x))
    (U τ : CompactType C)
    (j₀ : letI := U.action; letI := Y₀.coaction; Hom ℂ A (Vec U) Y₀.V)
    (j₁ : letI := U.action; letI := Y₁.coaction; Hom ℂ A (Vec U) Y₁.V)
    (hj : ∀ v, j₁ v = F (j₀ v))
    {E : Type} [AddCommGroup E] [Module ℂ E]
    (p₀ : Y₀.V →ₗ[ℂ] E) (p₁ : Y₁.V →ₗ[ℂ] E)
    (hp : ∀ v, p₁ (F v) = p₀ v)
    (i : letI := τ.action; letI := compactPieriTensorCoaction U (lemma47SymmetricSquare n)
      Hom ℂ A (Vec τ) ((Vec U) ⊗[ℂ] B))
    (x : Vec τ)
    (hx : letI := U.action; letI := τ.action
      letI := Y₀.coaction; letI := Y₁.coaction
      letI := compactPieriTensorCoaction U (lemma47SymmetricSquare n)
      (upperTensorActionEvaluation Y₁ j₁.toLinearMap p₁ -
        upperTensorActionEvaluation Y₀ j₀.toLinearMap p₀) (i x) ≠ 0)
    [IsSemisimpleRepresentation (κ Y₀.coaction)]
    (H : Y₀.V →ₗ⋆[ℂ] Y₀.V →ₗ[ℂ] ℂ)
    (hH : H.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < (H x x).re)
    (hK : ∀ k x y, H (κ Y₀.coaction k x) (κ Y₀.coaction k y) = H x y)
    (b : Vec τ →ₗ⋆[ℂ] Vec τ →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (hbpos : ∀ x, x ≠ 0 → 0 < (b x x).re)
    (hbK : ∀ k x y, b (κ τ.action k x) (κ τ.action k y) = b x y) :
    ∃ (X : g₀) (u : isotypic (κ U.action) (κ Y₀.coaction))
      (v : isotypic (κ τ.action) (κ Y₀.coaction)),
      H v.val (D ((1 : ℂ) ⊗ₜ[ℝ] X) u.val) ≠ 0 := by
  let c := lemma47SymmetricSquare n
  let d := compactPieriTensorCoaction U c
  let ρ := κ Y₀.coaction
  let μ := κ U.action
  let ν := κ τ.action
  let β := κ c
  let _ := U.action
  let _ := Y₀.coaction
  let _ := Y₁.coaction
  let _ := τ.action
  let _ := d
  have hA := compactCoordinateAlgebraicPointsSeparate n
  have hsep : SeparatingPointFamily
      (fun k : WithConv (C →ₐ[ℝ] ℝ) ↦ (ε k).ofConv) := by
    intro a b h
    apply compactOriginalRealPoints_separating n a b
    intro p
    exact h (toConv p)
  let _ : IsIrreducible ν := RationalComodule.restriction_irreducible ε hsep τ.action τ.simple
  let j : Representation.IntertwiningMap μ ρ :=
    ⟨j₀.toLinearMap, fun k ↦
      (pointHomEquiv hA U.action Y₀.coaction j₀).isIntertwining' (ε k)⟩
  let T₀ := (TensorProduct.lift D).comp ((TensorProduct.map upper j₀.toLinearMap).comp
    (TensorProduct.comm ℂ (Vec U) B).toLinearMap)
  let T : Representation.IntertwiningMap (Representation.tprod μ β) ρ := ⟨T₀, fun k ↦ by
    apply TensorProduct.ext'
    intro u w
    change D (upper (β k w)) (j₀ (μ k u)) =
      atPoint (ε k).ofConv Y₀.coaction (D (upper w) (j₀ u))
    have hJ : j₀ (μ k u) = ρ k (j₀ u) :=
      LinearMap.congr_fun (j.isIntertwining' k) u
    have hU := original_upper_moving_map_covariant (ε k) w
    calc
      _ = D (upper (β k w)) (ρ k (j₀ u)) := congrArg (D (upper (β k w))) hJ
      _ = D (atPoint (ε k).ofConv (P).adjoint (upper w)) (ρ k (j₀ u)) :=
        congrArg (fun Y ↦ D Y (ρ k (j₀ u))) hU.symm
      _ = _ := (hcov (ε k) (upper w) (j₀ u)).symm⟩
  have hTensor (k : WithConv (C →ₐ[ℝ] ℝ)) : κ d k = Representation.tprod μ β k := by
    apply TensorProduct.ext'
    intro u w
    exact atPoint_tensor (ε k).ofConv U.action c u w
  let i₀ := pointHomEquiv hA τ.action d i
  let a : Representation.IntertwiningMap ν (Representation.tprod μ β) :=
    ⟨i.toLinearMap, fun k ↦ by
      rw [← hTensor k]
      exact i₀.isIntertwining' (ε k)⟩
  have hT (u : Vec U) (X : B) : T (u ⊗ₜ[ℂ] X) = D (upper X) (j u) := by
    change T₀ (u ⊗ₜ[ℂ] X) = D (upper X) (j₀.toLinearMap u)
    simp only [T₀, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, TensorProduct.lift.tmul]
  have hEval :
      upperTensorActionEvaluation Y₁ j₁.toLinearMap p₁ -
        upperTensorActionEvaluation Y₀ j₀.toLinearMap p₀ = p₀.comp T₀ := by
    apply TensorProduct.ext'
    intro u X
    have hJ : j₁.toLinearMap u = F (j₀.toLinearMap u) := hj u
    have hD : Y₁.action (upper X) (j₁.toLinearMap u) =
        F (Y₀.action (upper X) (j₀.toLinearMap u) + D (upper X) (j₀.toLinearMap u)) :=
      (congrArg (Y₁.action (upper X)) hJ).trans (hAction (upper X) (j₀.toLinearMap u))
    have hTX : T₀ (u ⊗ₜ[ℂ] X) = D (upper X) (j₀.toLinearMap u) := hT u X
    simp only [LinearMap.sub_apply, upperTensorActionEvaluation_tmul, LinearMap.comp_apply]
    change p₁ (Y₁.action (upper X) (j₁.toLinearMap u)) -
      p₀ (Y₀.action (upper X) (j₀.toLinearMap u)) = p₀ (T₀ (u ⊗ₜ[ℂ] X))
    rw [hD, hp, map_add, add_sub_cancel_left, hTX]
  have ht : T (a x) ≠ 0 := by
    intro h
    apply hx
    rw [hEval]
    exact (congrArg p₀ h).trans (map_zero p₀)
  exact SectionThree.exists_real_coefficient_of_complex_action
    (K := WithConv (C →ₐ[ℝ] ℝ)) («g» := ↥g₀) (F := Vec τ) (U := Vec U)
    (V := ↥Y₀.V) (W := ↥B)
    μ ν ρ β j D upper T hT a x ht H hH hpos hK b hb hbpos hbK

end ClassicalFPP.SectionFour
