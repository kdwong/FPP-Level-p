import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialPlaneWallGeometry
import ClassicalFPP.SectionFourTrivialPrescribedWallFrobenius
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationSeparation
import ClassicalFPP.SectionFourTrivialPrescribedWallInjectivity
import ClassicalFPP.SectionFourTrivialPrescribedPlaneEvaluations
import ClassicalFPP.SectionFourTrivialPrescribedPlaneWallConstituents
import ClassicalFPP.SectionFourTrivialPlanePointCovariance
import ClassicalFPP.SectionFourTrivialPlaneTensorTransition
import ClassicalFPP.SectionFourTrivialPlaneNativeCentralSign
import ClassicalFPP.SectionFourTrivialWallCompactTangent
import ClassicalFPP.SectionFourTrivialWallCompactProduct
import ClassicalFPP.SectionFourTrivialPlaneRelativeTransition
import ClassicalFPP.SectionFourLemma47CompactPointProductEquiv

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false

open CategoryTheory LieAlgebra LieModule Matrix Representation WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000
set_option maxRecDepth 2600
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage
  prescribedComplementaryStandardModule prescribedComplementaryNativeEvaluation

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation prescribedWallRestrictionMap


variable {n m R j b : ℕ}
local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "C" => compactSymplecticCoordinateAlgebra r
local notation "B" x => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "grade" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ax" => Fin r ⊕ Fin r
local notation "κ" => complexPointHom C
local notation "W" x => originalNativeCompactWeight r (fun i ↦ ((x i : ℤ) : ℂ))

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "E" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x E).card

variable (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (n + 1) ⊕ Fin (n + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : Lemma47SplitBlock R j b → ℂ) (v : ℂ)

local notation "a" => s.descendingFlag i.castSucc
local notation "y" => s.descendingWall i
local notation "t'" => plateauTrivialLineParameters S t v
local notation "ρ" c => pointRepresentation c
local notation:max "V" Z:arg side:arg => prescribedWallRelativeStandardModule e d hd he S s href Z i side t v
local notation:max "ev" Z:arg side:arg => prescribedWallRelativeEvaluation e d hd he S s href Z i side t v
local notation:max "Std" Z:arg side:arg => prescribedComplementaryStandardModule e d hd he S s href Z t v
  (.some (complementaryFineIndex e d S i side))
local notation:max "Rmap" Z:arg side:arg => prescribedWallRestrictionMap e d hd he S s href Z i side t v

variable (p : Fin R) (q : Fin b) (sgn : Bool)

local notation "f" => prescribedPlaneLineFrame e p q
local notation "ε" => prescribedPlaneLineSign e p sgn
local notation:max "axisPos" k:arg => exchangeSignedAxes ε (Sum.inl (f (Sum.inl k)))
local notation "Jp" => (Sum.inl p : J)
local notation "Jq" => (Sum.inr (Sum.inr q) : J)
local notation "hpq" => (Sum.inl_ne_inr : Jp ≠ Jq)
local notation "L" => ComplementaryRootSignature.exchangeBlockMap Jp Jq hpq
local notation "lab" => (L ∘ lemma47ProductBlockLabel (n := n) e)
local notation "act" => some (⟨Jp,hpq⟩ : {z : J // z ≠ Jq})
local notation "K" => WithConv ((B y) →ₐ[ℂ] ℂ)
local notation "Q" => lemma47CompactIsotropicFrame e

/-- The plane-line exchange is injective on the prescribed ambient
multiplicity. The degree bound comes from the actual contributing
general linear constituent. -/
theorem prescribedPlaneLineWall_adjacent_injective
    (hcross : ∀ u z : Ax, (grade a u < grade a z ∧ grade y u = grade y z) ↔
      (prescribedPlaneLineRoot p q sgn).Crosses (prescribedWallLabel e u) (prescribedWallLabel e z))
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (hk₂ : 2 ≤ k p)
    (hgap : ((k p : ℝ) + 1) / 2 < ((prescribedPlaneLineRoot p q sgn).activeParameter t').re)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (u₀ : H.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ M : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction M u₀ = ((A : ℂ) * M.trace) • u₀)
    (hlower : ∀ M : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower M)) u₀ = 0)
    (δ τ : CompactType C) (μ ν : Fin r → ℤ)
    (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ Fin r)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ i, ν i ≤ (A : ℤ) + 1)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ (W μ))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ (W ν))
    (hocc : τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare r))) :
    let Z := lemma47SplitInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (F : Std Z false ⟶ Std Z true) (T : V Z false ⟶ V Z true),
      (∀ u, Rmap Z true (Representations.linearMap F u) = Representations.linearMap T (Rmap Z false u)) →
      PrescribedPlaneLowestNormalization e d hd he S s href i t v p q sgn Z (k p) T →
      Function.Injective (Representations.compactMultiplicityMap κ ((ρ τ.action).comp κ) F) := by
  classical
  intro Z F T hKS hnorm
  obtain ⟨hc,hEvals⟩ :=
    prescribedPlaneLineWall_relativeEvaluations e d hd he S s href i t v p q sgn hcross
      A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
  have hP := hEvals.1
  have hP' := hEvals.2.1
  have hGrades := prescribedPlaneLineWall_grade e d hd he S s href i p q sgn hcross hc
  have hgrade := hGrades.1
  have hactive := hGrades.2.1
  have hother := hGrades.2.2
  let c := y (f (.inl 2))
  let j₀ := lemma47PlaneLineWallLie f ε y hc
  let coeff := Z.action.comp
    (associatedPlaneWall_fineLeviInclusion f ε e d p sgn
      (prescribedPlaneLineFrame_plane e p q) (prescribedPlaneLineSign_plane e p q sgn))
  letI : LieRingModule planeLie Z.V := LieRingModule.compLieHom Z.V (coeff.comp planeLie.incl)
  letI : LieModule ℂ planeLie Z.V := LieModule.compLieHom Z.V (coeff.comp planeLie.incl)
  have hcoeff := hEvals.2.2.1
  have hSmall := hEvals.2.2.2
  let π : Representation ℂ K (V Z false).V := pointRepresentation («B» := B y) (V Z false).coaction
  let T₀ := restrictMorphismToAllPoints («X» := V Z false) (Y := V Z true) T
  let Γ := (V Z false).action.comp j₀
  let xpos := t' Jq
  let tpos := if sgn then -t' Jp else t' Jp
  have hnum : xpos - tpos - ((k p : ℂ) + 1) / 2 ≠ 0 :=
    (prescribedPlaneLine_transition_regular p q sgn t' m k (by
      cases sgn <;> exact hgap)).1
  have hsep : ∀ z z' : (V Z false).V, (∀ g, ev Z false (π g z) = ev Z false (π g z')) → z = z' := by
    intro z z' h
    apply sub_eq_zero.mp
    apply prescribedWall_relativeEvaluation_separates e d hd he S s href Z i false t v
    intro g
    change ev Z false (π g (z-z')) = 0
    rw [map_sub,map_sub,h g,sub_self]
  obtain ⟨cα,hSymmetric⟩ := exists_planeWall_symmetricCoaction f y ε c hgrade hactive hother hc
  have hα := hSymmetric.1
  have hDα := hSymmetric.2
  apply prescribedWall_adjacent_injective e d hd he S s href Z i t v L
    (prescribedPlaneLineWall_label e d hd he S s href i p q sgn hcross) τ F T hKS
  intro θ jOld EOld hjOld hEOld g D hD F₀ hF₀ hEv hdet
  have hQ := lemma47CompactIsotropicFrame_supported e L
  obtain ⟨b,hb,hLie⟩ := exists_wallExchange_compactFrame lab f ε y (V Z false) τ
    jOld Q hQ.1 hQ.2 EOld hEOld
  let jNew := (MulAut.conj b⁻¹).toMonoidHom.comp jOld
  obtain ⟨Enew,hEnew⟩ := framedWallPoint_changeFrame («K» := K) lab θ jOld b
  let gNew := g.comp Enew.toIntertwiningMap
  let aeq := prescribedPlaneLineActiveEquiv e p q
  let G := ((Units.map (Matrix.reindexAlgEquiv ℂ ℂ aeq.symm).toMonoidHom).comp
    (MonoidHom.fst _ _)).comp ((matrixBlockPoints_activeEquiv lab act).toMonoidHom.comp jNew)
  let ZP := (originalNativeSymplecticMatrixCoordinates r).points (wallSignCompactPoint ε)
  let frame := Q * matrixBlockPointsEmbedding lab b
  have hb' : Q * matrixBlockPointsEmbedding lab b = ZP⁻¹ := by
    apply Units.ext
    rw [hb]
    exact (wallSignCompactPoint_inv_native ε).symm.trans
      (congrArg Units.val (map_inv (originalNativeSymplecticMatrixCoordinates r).points
        (wallSignCompactPoint ε)))
  have hbinv : (frame⁻¹).val = Matrix.diagonal (fun k ↦ if ε k then -Complex.I else 1) := by
    rw [show frame = ZP⁻¹ from hb',inv_inv]
    exact wallSignCompactPoint_native ε
  have hj (z : K) : matrixBlockPointsEmbedding lab (jNew z) =
      ZP * lemma47SignedWallNativePoint y z * ZP⁻¹ := by
    change matrixBlockPointsEmbedding lab (b⁻¹ * jOld z * (b⁻¹)⁻¹) = _
    rw [inv_inv,map_mul,map_mul,map_inv,hjOld]
    calc
      _ = (Q * matrixBlockPointsEmbedding lab b)⁻¹ * lemma47SignedWallNativePoint y z *
        (Q * matrixBlockPointsEmbedding lab b) := by group
      _ = _ := by rw [hb',inv_inv]
  have hG (z : K) : (G z).val = planeWallActiveMatrix f y ε z := by
    let Ψ := (originalNativeSymplecticMatrixCoordinates r).points
    let s₀ := wallSignCompactPoint ε
    let k₀ := BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y) z
    have hpoint : Ψ (s₀ * k₀ * s₀⁻¹) = ZP * lemma47SignedWallNativePoint y z * ZP⁻¹ :=
      (map_mul Ψ (s₀ * k₀) s₀⁻¹).trans
        (congrArg₂ (· * ·) (map_mul Ψ s₀ k₀) (map_inv Ψ s₀))
    ext u v
    have h := congrFun (congrFun (framedWallPoint_blockMatrix lab act y ZP⁻¹ jNew
      (fun z ↦ by rw [hj,inv_inv]) z) (aeq u)) (aeq v)
    rw [inv_inv] at h
    exact h.trans (congrArg (fun M : Matrix.GeneralLinearGroup (Fin r) ℂ ↦
      M.val (f (.inl u)) (f (.inl v))) hpoint.symm)
  let GO : K →* planeOrthogonalMatrixGroup := G.codRestrict _ (fun z ↦ by
    change (G z).val.transpose * (G z).val = 1
    rw [hG]
    exact planeWallActiveMatrix_orthogonal f y ε c hgrade hactive hother z)
  have hdet' : ∃ z ∈ D.toSubmodule, ev Z false (gNew z) ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := hdet
    refine ⟨θ b⁻¹ z,D.apply_mem_toSubmodule b⁻¹ hz,?_⟩
    change ev Z false (g (Enew (θ b⁻¹ z))) ≠ 0
    rw [hEnew, self_inv_apply]
    exact hn
  obtain ⟨D₃,ω,_,⟨U₃⟩⟩ := matrixBlockAtom_rationalActiveTensor lab act τ.action D hD aeq.symm
  let σ : Representation ℂ K ω := ω.ρ.comp
    ((MonoidHom.snd _ _).comp ((matrixBlockPoints_activeEquiv lab act).toMonoidHom.comp jNew))
  let H.obj.V := Fin D₃.dim → ℂ
  let τ₀ : Representation ℂ K H.obj.V := (ρ D₃.action).comp ((lemma47NativePointOfMatrixHom 3).comp G)
  let U₀ : (τ₀.tprod σ).Equiv (D.toRepresentation.comp jNew) :=
    Representation.Equiv.mk U₃.toLinearEquiv (fun z ↦ U₃.toIntertwiningMap.isIntertwining' (jNew z))
  let inc : Representation.IntertwiningMap (D.toRepresentation.comp jNew) (θ.comp jNew) :=
    ⟨D.toSubmodule.subtype,fun _ ↦ rfl⟩
  let tensorInclusion := inc.comp U₀.toIntertwiningMap
  let g₃ := gNew.comp tensorInclusion
  obtain ⟨w₀,hw₀⟩ : ∃ w₀ : ω, (ev Z false).comp
      (g₃.toLinearMap.comp ((TensorProduct.mk ℂ H.obj.V ω).flip w₀)) ≠ 0 := by
    by_contra! h
    have he : (ev Z false).comp g₃.toLinearMap = 0 := by
      apply TensorProduct.ext'
      intro u w
      exact DFunLike.congr_fun (h w) u
    obtain ⟨z,hz,hn⟩ := hdet'
    obtain ⟨u,hu⟩ := U₃.toLinearEquiv.surjective ⟨z,hz⟩
    apply hn
    have hz' := DFunLike.congr_fun he u
    change ev Z false (gNew (U₃.toLinearEquiv u).val) = 0 at hz'
    rw [hu] at hz'
    exact hz'
  let ψ := (ev Z false).comp (g₃.toLinearMap.comp ((TensorProduct.mk ℂ H.obj.V ω).flip w₀))
  have hTensorAction (X : compactLie) (u : H.obj.V) (w : ω) :
      originalCompactMatrixAction r τ.action (exchangeBlockMatrix f X.val)
        (U₃ (u ⊗ₜ[ℂ] w)).val =
      (U₃ (originalCompactMatrixAction 3 D₃.action X.val u ⊗ₜ[ℂ] w)).val := by
    have ht := matrixBlock_activeTensor_action lab act τ.action D ω.ρ aeq.symm D₃ U₃
      X.val (u ⊗ₜ[ℂ] w)
    rw [matrixBlock_activeTensor_frame_eq lab act aeq f (fun i ↦ rfl),
      TensorProduct.map_tmul,LinearMap.id_apply] at ht
    exact ht
  have hLie' (X : compactLie) (u : H.obj.V) (w : ω) :
      Γ X.val (g₃ (u ⊗ₜ[ℂ] w)) =
          g₃ (originalCompactMatrixAction 3 D₃.action X.val u ⊗ₜ[ℂ] w) := by
    have hsk : -X.val.transpose = X.val := by
      rw [(LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property,neg_neg]
    have h := hLie g X.val hsk (j₀ X.val).property (U₃ (u ⊗ₜ[ℂ] w)).val
    change Γ X.val (g (Enew (U₃ (u ⊗ₜ[ℂ] w)).val)) =
      g (Enew (U₃ (originalCompactMatrixAction 3 D₃.action X.val u ⊗ₜ[ℂ] w)).val)
    rw [hEnew,hEnew,← hTensorAction]
    exact h
  have hParabolic (Y : planeParabolic) (z : (V Z false).V) :
      ev Z false (Γ Y.val z) = normalizedPlaneInducingAction
        (planeUntwistedAction (D := Z.V)) xpos tpos Y (ev Z false z) :=
    (hP Y z).trans (congrArg
      (fun A ↦ normalizedPlaneInducingAction A xpos tpos Y (ev Z false z)) hcoeff.symm)
  have hOpposite (Y : oppositePlaneParabolic) (z : (V Z true).V) :
      ev Z true ((V Z true).action (j₀ Y.val) z) = normalizedOppositePlaneInducingAction
        (planeUntwistedAction (D := Z.V)) xpos tpos Y (ev Z true z) :=
    (hP' Y z).trans (congrArg
      (fun A ↦ normalizedOppositePlaneInducingAction A xpos tpos Y (ev Z true z)) hcoeff.symm)
  have hHψ (u : H.obj.V) : ψ (originalCompactMatrixAction 3 D₃.action cartanH.val u) =
      2 • ⁅planeH, ψ u⁆ := by
    have h := hParabolic planeCartanParabolic (g₃ (u ⊗ₜ[ℂ] w₀))
    have hε := h.trans (normalizedPlaneInducingAction_cartan (D := Z.V) xpos tpos
      (ev Z false (g₃ (u ⊗ₜ[ℂ] w₀))))
    have hψ := (congrArg (ev Z false) (hLie' cartanH u w₀).symm).trans hε
    exact hψ.trans ((two_smul ℂ (⁅planeH,ψ u⁆ : Z.V)).trans (two_nsmul _).symm)
  have hbd (u : H.obj.V) (hu : u ≠ 0) (z : ℂ)
      (hz : originalCompactMatrixAction 3 D₃.action cartanH.val u = (2*z) • u) :
      ∃ j : ℤ, z = (j : ℂ) ∧ |j| ≤ (k p : ℤ) + 1 := by
    let x₀ := f (.inl 0)
    let x₁ := f (.inl 1)
    have hx : x₀ ≠ x₁ := fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (Sum.inl.inj ((f).injective h))
    have hz₀ : ∃ u ∈ D.toSubmodule, F₀ (atPoint (lemma47NativePointOfMatrix r Q).ofConv τ.action u) ≠ 0 := by
      obtain ⟨u,hu,hn⟩ := hdet
      exact ⟨u,hu,fun hzero ↦ hn ((hEv u).trans hzero)⟩
    let v₀ := U₃ (u ⊗ₜ[ℂ] w₀)
    have hv₀ : (v₀ : Fin τ.dim → ℂ) ≠ 0 := by
      have hw : w₀ ≠ 0 := fun he ↦ hw₀ (by subst w₀; ext; simp)
      obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
      intro he
      have h : u ⊗ₜ[ℂ] w₀ = 0 := by
        apply U₃.toLinearEquiv.injective
        rw [map_zero]
        exact Subtype.ext he
      have hz := congrArg (LinearMap.tensorComponent ψ) h
      exact hu (by simpa only [LinearMap.tensorComponent_tmul,hψ,one_smul,map_zero] using hz)
    apply prescribedPlaneLineWall_rotation_bound e d hd he A hA k hk H hH u₀ hu₀
      hscalar hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc p q D hD F₀ hz₀ hF₀
      x₀ x₁ (prescribedPlaneLineAxis_active e p q 0) (prescribedPlaneLineAxis_active e p q 1)
      hx v₀ z hv₀
    have h := hTensorAction cartanH u w₀
    rw [hz, ← TensorProduct.smul_tmul', map_smul, plane_cartanH_exchangeBlockMatrix f,
      map_smul, LinearMap.smul_apply] at h
    change Complex.I • originalCompactMatrixAction r τ.action
      (Matrix.single x₁ x₀ (1 : ℂ) - Matrix.single x₀ x₁ 1) v₀.val = z • v₀.val
    apply smul_right_injective (Fin τ.dim → ℂ) (by norm_num : (2 : ℂ) ≠ 0)
    exact (mul_smul (2 : ℂ) Complex.I _).symm.trans
      (h.trans (mul_smul (2 : ℂ) z v₀.val))
  obtain ⟨eigenvalue,hEigenSquare,hEigen⟩ := planeNativeCentralSign D₃
  let lie := (originalCompactMatrixAction 3 D₃.action).comp compactLie.incl
  letI : LieRingModule compactLie H.obj.V := LieRingModule.compLieHom H.obj.V lie
  letI : LieModule ℂ compactLie H.obj.V := LieModule.compLieHom H.obj.V lie
  obtain ⟨S₀,l₀,z₀,hS₀,P₀,hl₀,hψ₀,hstab⟩ :=
    planeNativeDegree_of_partialEvaluation D₃.action (k p) hSmall ψ hw₀ hHψ hbd eigenvalue hEigen
  letI : LieModule.IsIrreducible ℂ compactLie S₀ :=
    (TauCeti.isIrreducible_iff_isAtom S₀).2 hS₀
  letI : FiniteDimensional ℂ S₀ := inferInstanceAs (FiniteDimensional ℂ S₀.toSubmodule)
  let θ₀ : Representation ℂ K S₀ := (planeNativeOrthogonalType D₃.action S₀.toSubmodule hstab).comp GO
  let I₀ : (θ₀.tprod σ).IntertwiningMap (τ₀.tprod σ) :=
    ⟨S₀.toSubmodule.subtype.rTensor ω,fun z ↦ by
      apply TensorProduct.ext'
      intro u w
      rfl⟩
  let F₁ := g₃.comp I₀
  let iS := EOld.toIntertwiningMap.comp (Enew.toIntertwiningMap.comp (tensorInclusion.comp I₀))
  let cAmb := corestrictRationalComodule (lemma47SplitCompactComplexRestriction y).toCoalgHom τ.action
  let iR : (θ₀.tprod σ).IntertwiningMap (ρ cAmb) :=
    ⟨iS.toLinearMap,fun z ↦ LinearMap.ext fun u ↦ by
      change iS ((θ₀.tprod σ) z u) = atPoint z.ofConv cAmb (iS u)
      exact (iS.isIntertwining _ _ z u).trans
        (pairCoordinate_corestrict_atPoint (lemma47SplitCompactComplexRestriction y)
          τ.action z.ofConv (iS u)).symm⟩
  have hi₀ : Function.Injective I₀ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := ↥ω)
      S₀.toSubmodule.subtype S₀.toSubmodule.injective_subtype
  have hiR : Function.Injective iR := EOld.toLinearEquiv.injective.comp
    (Enew.toLinearEquiv.injective.comp
      ((Subtype.val_injective.comp U₃.toLinearEquiv.injective).comp hi₀))
  let frameAction := (ρ τ.action) (lemma47NativePointOfMatrix r frame)
  have hFrame (u : S₀) (w : ω) :
      iR (u ⊗ₜ[ℂ] w) = frameAction (U₃ (u.val ⊗ₜ[ℂ] w)).val := by
    change EOld (Enew (U₃ (u.val ⊗ₜ[ℂ] w)).val) = _
    rw [hEOld,hEnew]
    let P := lemma47NativePointOfMatrixHom r
    let B₀ := matrixBlockPointsEmbedding lab b
    change (ρ τ.action) (P Q) ((ρ τ.action) (P B₀) _) = (ρ τ.action) (P (Q * B₀)) _
    rw [map_mul P,map_mul,Module.End.mul_apply]
  have hiL (X : compactLie) (u : S₀) (w : ω)
      (D₀ : AlgebraicGroupLieAlgebra ℂ (B y))
      (hD₀ : (lemma47SplitLeviPair y).inclusion D₀ = j₀ X.val) :
      (letI := cAmb; lieAction _ D₀ (iR (u ⊗ₜ[ℂ] w))) = iR (⁅X,u⁆ ⊗ₜ[ℂ] w) := by
    have hsk : -X.val.transpose = X.val := by
      rw [(LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property,neg_neg]
    obtain ⟨D₁,hD₁,hM⟩ := exists_wallCompactTangent_of_signedExchange f ε y X.val hsk (j₀ X.val).property
    have hsame : D₀ = D₁ := lemma47SplitCompactTangent_inclusion_injective y
      (hD₀.trans (Subtype.ext hD₁).symm)
    subst D₀
    let t₁ := coordinateTangentMap (lemma47SplitCompactComplexRestriction y) D₁
    let E₁ := originalCompactTangentEquiv r
    let E₂ := originalNativeCompactLieEquiv r
    have hM' : E₂ (E₁.symm t₁) =
        frame.val * exchangeBlockMatrix f X.val * (frame⁻¹).val :=
      hM.trans (congrArg₂ (fun A B' ↦ A * exchangeBlockMatrix f X.val * B') hb.symm hbinv.symm)
    have hDer (v₁ : Fin τ.dim → ℂ) : (letI := cAmb; lieAction _ D₁ v₁) =
        originalCompactMatrixAction r τ.action (E₂ (E₁.symm t₁)) v₁ := by
      change LinearMap.tensorComponent (tangentFunctional (B y) D₁)
        (TensorProduct.map LinearMap.id (lemma47SplitCompactComplexRestriction y).toCoalgHom.toLinearMap
          (τ.action.coact v₁)) = LinearMap.tensorComponent
        (tangentFunctional _ (E₁ (E₂.symm (E₂ (E₁.symm t₁))))) (τ.action.coact v₁)
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply,
        ← coordinateTangentMap_functional (lemma47SplitCompactComplexRestriction y) D₁,
        E₂.symm_apply_apply, E₁.apply_symm_apply]
    calc
      _ = originalCompactMatrixAction r τ.action (E₂ (E₁.symm t₁)) (iR (u ⊗ₜ[ℂ] w)) := hDer _
      _ = frameAction (originalCompactMatrixAction r τ.action (exchangeBlockMatrix f X.val)
          (U₃ (u.val ⊗ₜ[ℂ] w)).val) := by
        rw [hM',hFrame]
        exact originalCompactMatrixAction_conjugate_atPoint r τ.action frame
          (exchangeBlockMatrix f X.val) (U₃ (u.val ⊗ₜ[ℂ] w)).val
      _ = iR (⁅X,u⁆ ⊗ₜ[ℂ] w) :=
        (congrArg frameAction (hTensorAction X u.val w)).trans (hFrame ⁅X,u⁆ w).symm
  have hF₁ : (ev Z false).comp F₁.toLinearMap ≠ 0 := by
    intro h
    apply hψ₀
    apply LinearMap.ext
    intro u
    exact DFunLike.congr_fun h (u ⊗ₜ[ℂ] w₀)
  have hZ := lemma47AssociatedPlaneWall_circle f ε e d hd he p (.inr q) sgn false
    (prescribedPlaneLineFrame_plane e p q) (prescribedPlaneLineFrame_line e p q)
    (prescribedPlaneLineSign_plane e p q sgn) (prescribedPlaneLineSign_line e p q sgn)
    A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
  have hZadj (g : WithConv ((B x) →ₐ[ℂ] ℂ)) z :
      ⁅planeH,(ρ Z.coaction) g z⁆ =
      (planeOrthogonalGenericMatrix.map ((prescribedPlaneFineProjection e d hd he p) g).ofConv).det •
        (ρ Z.coaction) g ⁅planeH,z⁆ := by
    exact hZ.2.2 g.ofConv z
  have hnonzero : T₀.comp F₁ ≠ 0 := by
    rcases hl₀ with rfl | rfl
    · intro hzero
      apply hF₁
      apply TensorProduct.ext'
      intro u w
      let partialEvaluation := F₁.toLinearMap.comp ((TensorProduct.mk ℂ S₀ ω).flip w)
      have h := hnorm hc z₀ P₀ partialEvaluation (fun X u ↦ (hLie' X u.val w).symm) u
      have hz : T₀ (F₁ (u ⊗ₜ[ℂ] w)) = 0 := DFunLike.congr_fun hzero (u ⊗ₜ[ℂ] w)
      exact h.symm.trans ((congrArg (ev Z true) hz).trans (map_zero (ev Z true)))
    · exact prescribedPlaneLineWall_raised_nonzero e d hd he S s href Z i t v p q sgn
        hc hgrade hactive hother cα hα hDα GO hG σ (k p) hk₂ hSmall xpos tpos
        hParabolic hOpposite hsep
        D₃.action S₀ hstab eigenvalue hEigenSquare hEigen z₀ P₀ T F₁ hF₁ cAmb iR hiR hiL
        jNew hj ω.ρ rfl hZ.2.1 hZadj hnorm hnum
  obtain ⟨z,hz⟩ : ∃ z, (T₀.comp F₁) z ≠ 0 := by
    by_contra! h
    apply hnonzero
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    exact h z
  let u := (U₃ (I₀ z)).val
  refine ⟨θ b u,D.apply_mem_toSubmodule b (U₃ (I₀ z)).property,?_⟩
  change T₀ (g (θ b u)) ≠ 0
  intro hz₀
  apply hz
  change T₀ (g (Enew u)) = 0
  rw [hEnew]
  exact hz₀

end ClassicalFPP.SectionFour
