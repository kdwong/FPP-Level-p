import AlgebraicFPP.Symplectic.ProjectedAction
import ClassicalFPP.SectionFourTrivialAlgebraicPlaneInvolution
import ClassicalFPP.SectionFourTrivialOppositeFlagCoordinates

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour.RealPlane
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n m R j b : ℕ}

local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation:max "P" n:arg => originalSymplecticCartanPair n
local notation:max "θ" n:arg => complexificationLieEquiv (P n).theta
local notation:max "M" n:arg => symplecticComplexification («I» := Fin n)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "x" => lemma47SplitAxis I e d
local notation "L" => lemma47SplitLeviPair x
local notation "l" => lemma47OriginalSplitLeviLie n x
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x

section Tensor

variable {C h : Type} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing h] [LieAlgebra ℂ h] {Q : GKCoordinates C h} [Q.Presentation]

/-- A compact-colinear linear automorphism which exchanges the Lie actions
of pairs related by `r`. -/
private def ImplementsCartan (r : h → h → Prop) (Z : Representations.{0} Q) : Prop :=
  ∃ U : Z.V ≃ₗ[ℂ] Z.V,
    (∀ (X Y : h) v, r X Y → U (Z.action X v) = Z.action Y (U v)) ∧
    Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor C).comp Z.coact

variable (r : h → h → Prop)

private theorem implementsCartan_tensor
    {V W : Representations.{0} Q} (hB : AlgebraicPointsSeparate C)
    (hV : ImplementsCartan (Q := Q) r V) (hW : ImplementsCartan (Q := Q) r W) :
    ImplementsCartan (Q := Q) r (Representations.rationalTensorProduct V W) := by
  obtain ⟨F, hF, hFC⟩ := hV
  obtain ⟨E, hE, hEC⟩ := hW
  refine ⟨TensorProduct.congr F E, ?_, ?_⟩
  · intro X Y z hXY
    have h :
        (TensorProduct.congr F E).toLinearMap.comp
          ((Representations.rationalTensorProduct V W).action X) =
        ((Representations.rationalTensorProduct V W).action Y).comp
          (TensorProduct.congr F E).toLinearMap := by
      apply TensorProduct.ext'
      intro v w
      change (TensorProduct.congr F E) ((V.rationalTensorProduct W).action X (v ⊗ₜ[ℂ] w)) =
        (V.rationalTensorProduct W).action Y ((TensorProduct.congr F E) (v ⊗ₜ[ℂ] w))
      rw [Representations.rationalTensorProduct_action_tmul V W X v w]
      simp only [map_add, TensorProduct.congr_tmul]
      rw [Representations.rationalTensorProduct_action_tmul V W Y (F v) (E w), hF X Y v hXY, hE X Y w hXY]
    exact DFunLike.congr_fun h z
  · symm
    apply colinear_of_algebraicPoints hB
    intro p z
    have h :
        (TensorProduct.congr F E).toLinearMap.comp
          (atPoint p (Representations.rationalTensorProduct V W).coaction) =
        (atPoint p (Representations.rationalTensorProduct V W).coaction).comp
          (TensorProduct.congr F E).toLinearMap := by
      apply TensorProduct.ext'
      intro v w
      letI := V.coaction
      letI := W.coaction
      rw [Representations.rationalTensorProduct_coaction]
      change TensorProduct.congr F E (atPoint p (tensor ℂ C V.V W.V) (v ⊗ₜ[ℂ] w)) =
        atPoint p (tensor ℂ C V.V W.V) (TensorProduct.congr F E (v ⊗ₜ[ℂ] w))
      rw [TensorProduct.congr_tmul, atPoint_tensor, atPoint_tensor, TensorProduct.congr_tmul]
      exact congrArg₂ (fun v w ↦ v ⊗ₜ[ℂ] w)
        (atPoint_natural p F.toLinearMap hFC.symm v).symm
        (atPoint_natural p E.toLinearMap hEC.symm w).symm
    exact DFunLike.congr_fun h z

private theorem implementsCartan_fold (hB : AlgebraicPointsSeparate C)
    (xs : List (Representations.{0} Q)) (Z : Representations.{0} Q)
    (hZ : ImplementsCartan (Q := Q) r Z) (hxs : ∀ X ∈ xs, ImplementsCartan (Q := Q) r X) :
    ImplementsCartan (Q := Q) r (xs.foldr Representations.rationalTensorProduct Z) := by
  induction xs with
  | nil => exact hZ
  | cons X xs ih =>
    exact implementsCartan_tensor r hB (hxs X (List.mem_cons_self ..))
      (ih (fun Y hY ↦ hxs Y (List.mem_cons_of_mem _ hY)))

end Tensor

private def originalLeviCartanRelation (y : Fin n → ℝ)
    (X Y : lemma47OriginalSplitLeviLie n y) : Prop :=
  X.val = θ n Y.val

private def ImplementsOnLevi
    (frame : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (grades : Lemma47SplitBlock R j b → ℝ)
    (Z : Representations.{0} (lemma47SplitLeviPair
      (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) frame grades))) : Prop :=
  let w := lemma47SplitAxis (@lemma47SplitBlockAxes R j b) frame grades
  ImplementsCartan (Q := lemma47SplitLeviPair w) (originalLeviCartanRelation w) Z

set_option maxHeartbeats 400000 in
private theorem implementsCartan_plane
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (i : Fin R) :
    ImplementsOnLevi e d (lemma47SplitInducingPlane e d hd he k hk i) := by
  let F := planeDiscreteCartanEquiv
  let idx : Lemma47SplitBlock R j b := .inl i
  let f := lemma47SplitDerivedPlaneProjection
    (@lemma47SplitBlockAxes R j b) e d hd he idx (Equiv.refl (Fin 2))
  let a := lemma47SplitPlaneCoordinate
    (@lemma47SplitBlockAxes R j b) e d hd he idx (Equiv.refl (Fin 2))
  let C := planeDiscreteRationalCompact (k i) (hk i)
  refine ⟨F, ?_, ?_⟩
  · intro X Y v hXY
    change F (planeDiscreteLieAction (k i) (f X) v) =
      planeDiscreteLieAction (k i) (f Y) (F v)
    have hf : f X = planeCartanTranspose (f Y) := by
      change X.val = θ n Y.val at hXY
      let g := lemma47SplitPositiveLieProjection (@lemma47SplitBlockAxes R j b) e d hd he idx
      have h₁ : g X = -(g Y).transpose := by
        have h := symplecticComplexification_theta (P n).theta (fun _ ↦ rfl) Y.val
        rw [← hXY] at h
        ext a b
        exact congrFun (congrFun h _) _
      change planeTracelessProjection (g X) = planeCartanTranspose (planeTracelessProjection (g Y))
      rw [h₁, planeTracelessProjection_cartanTranspose]
    rw [planeDiscreteCartanEquiv_lie, hf, planeCartanTranspose_involutive]
  · let f := F.toLinearMap
    let q := a.toCoalgHom.toLinearMap
    have hc : (lemma47SplitInducingPlane e d hd he k hk i).coaction =
        corestrictRationalComodule a.toCoalgHom C := by
      unfold lemma47SplitInducingPlane lemma47SplitDiscretePlaneModule
      rw [projectedModule_coaction, planeDiscreteRationalModule_coaction]
    unfold Representations.coact
    rw [hc]
    change ((TensorProduct.map LinearMap.id q).comp C.coact).comp f =
      (TensorProduct.map f LinearMap.id).comp ((TensorProduct.map LinearMap.id q).comp C.coact)
    have hF : C.coact.comp f = (TensorProduct.map f LinearMap.id).comp C.coact :=
      planeDiscreteCartanEquiv_coact (k i)
    rw [LinearMap.comp_assoc, hF]
    simp only [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]

set_option maxHeartbeats 400000 in
private theorem implementsCartan_line (A : ℕ) (i : Fin j ⊕ Fin b) :
    ImplementsOnLevi e d (lemma47SplitInducingLine e d hd he A i) := by
  refine ⟨LinearEquiv.refl ℂ _, fun _ _ _ _ ↦ rfl, ?_⟩
  simp only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]

set_option maxHeartbeats 1530000 in
private theorem implementsCartan_residual (H : Representations.{0} (originalSymplecticCartanPair m).pairCoordinates) :
    ImplementsOnLevi e d (lemma47SplitResidualModule I e d hd he (Equiv.refl (Fin m)) H) := by
  let a := lemma47SplitResidualCoordinate I e d hd he (Equiv.refl (Fin m))
  let g := lemma47SplitResidualOriginalLieProjection I e d hd (Equiv.refl (Fin m))
  let k := originalCartanCompactPoint m
  let F : H.V ≃ₗ[ℂ] H.V :=
    { atPoint k.ofConv H.coaction with
      invFun := atPoint k⁻¹.ofConv H.coaction
      left_inv := fun z ↦ by
        change atPoint k⁻¹.ofConv H.coaction (atPoint k.ofConv H.coaction z) = z
        rw [← atPoint_convMul H.coaction k⁻¹ k z, inv_mul_cancel, atPoint_convOne]
      right_inv := fun z ↦ by
        change atPoint k.ofConv H.coaction (atPoint k⁻¹.ofConv H.coaction z) = z
        rw [← atPoint_convMul H.coaction k k⁻¹ z, mul_inv_cancel, atPoint_convOne] }
  refine ⟨F, ?_, ?_⟩
  · intro X Y v hXY
    change atPoint k.ofConv H.coaction (H.action (g X) v) =
      H.action (g Y) (atPoint k.ofConv H.coaction v)
    rw [H.atPoint_action, originalCartanCompactPoint_adjoint]
    congr 1
    apply congrArg (fun T ↦ H.action T)
    apply (M m).injective
    apply Subtype.ext
    change (M m (θ m (g X))).val = (M m (g Y)).val
    rw [symplecticComplexification_theta (P m).theta (fun _ ↦ rfl)]
    change X.val = θ n Y.val at hXY
    let q := ((Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.refl (Fin m))).symm.trans
      (lemma47ZeroSplitFibreEquiv I e d hd))
    have h₀ (Z : l) :
        (M m (g Z)).val =
          (M n Z.val).val.submatrix (fun i ↦ (q i).val) (fun i ↦ (q i).val) := by
      dsimp only [g, lemma47SplitResidualOriginalLieProjection, LieHom.comp_apply]
      rw [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply] <;> (ext row column <;> rfl)
    rw [h₀, h₀, hXY, symplecticComplexification_theta (P n).theta (fun _ ↦ rfl)]
    ext i j
    simp
  · have hres : (lemma47SplitResidualModule I e d hd he (Equiv.refl (Fin m)) H).coaction =
        corestrictRationalComodule a.toCoalgHom H.coaction := by
      unfold lemma47SplitResidualModule
      exact projectedModule_coaction _ _ a g
        (lemma47SplitResidualOriginalLieProjection_inclusion I e d hd he (Equiv.refl (Fin m)))
        (lemma47SplitResidualOriginalLieProjection_adjoint I e d hd he (Equiv.refl (Fin m))) H
    unfold Representations.coact
    rw [hres]
    symm
    apply colinear_of_algebraicPoints
      (lemma47SplitCompactAlgebraicPointsSeparate (R := R) (j := j) (b := b) (m := m) e d hd he)
    intro p v
    change F (atPoint p (corestrictRationalComodule a.toCoalgHom H.coaction) v) =
      atPoint p (corestrictRationalComodule a.toCoalgHom H.coaction) (F v)
    rw [pairCoordinate_corestrict_atPoint, pairCoordinate_corestrict_atPoint]
    change atPoint k.ofConv H.coaction (atPoint (p.comp a.toAlgHom) H.coaction v) =
      atPoint (p.comp a.toAlgHom) H.coaction (atPoint k.ofConv H.coaction v)
    rw [← atPoint_convMul H.coaction k (WithConv.toConv (p.comp a.toAlgHom)),
      ← atPoint_convMul H.coaction (WithConv.toConv (p.comp a.toAlgHom)) k,
      originalCartanCompactPoint_central]

set_option maxHeartbeats 400000 in
/-- The prescribed inducing coefficient implements the Cartan involution
by the tensor product of the plane sign maps, the identity on the
parity characters, and the compact Cartan point on the residual factor. -/
theorem exists_lemma47SplitInducingCoefficient_cartanEquiv
    (A : ℕ) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (H : Representations.{0} (originalSymplecticCartanPair m).pairCoordinates) :
    let Z := lemma47SplitInducingCoefficient e d hd he A k hk H
    ImplementsOnLevi e d Z := by
  change ImplementsOnLevi e d (lemma47SplitInducingCoefficient e d hd he A k hk H)
  have hB : AlgebraicPointsSeparate B :=
    lemma47SplitCompactAlgebraicPointsSeparate (R := R) (j := j) (b := b) (m := m) e d hd he
  unfold ImplementsOnLevi lemma47SplitInducingCoefficient
  apply implementsCartan_fold (originalLeviCartanRelation x) hB
  · apply implementsCartan_fold (originalLeviCartanRelation x) hB
    · apply implementsCartan_fold (originalLeviCartanRelation x) hB
      · exact implementsCartan_residual e d hd he H
      · intro Z hZ
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hZ
        exact implementsCartan_line e d hd he A (.inr i)
    · intro Z hZ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hZ
      exact implementsCartan_line e d hd he A (.inl i)
  · intro Z hZ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hZ
    exact implementsCartan_plane e d hd he k hk i

end ClassicalFPP.SectionFour
