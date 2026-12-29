import SharedGK.Modules.Basic
import SharedGK.LowestTypes.AmbientObject

/-! Invariant forms on the Levi object and simultaneous comparison of isotypic subspaces. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive

local notation "γ" => Q.leviPairConjugation C.realAdjoint

/-- Hermitian invariance on a Levi algebra specified by conjugation. The
compact identity uses the whole algebraic group, including every component. -/
def IsLeviForm (W : GK.{0} J) (b : W.V →ₗ⋆[ℂ] W.V →ₗ[ℂ] ℂ) : Prop :=
  b.IsSymm ∧ b.Nondegenerate ∧
    (∀ X v w, b (W.lieAction X v) w = b v (-W.lieAction ((γ).lie X) w)) ∧
    ∀ k v w, b (W.compactAction ((γ).coordinate.point k) v) (W.compactAction k w) = b v w

private theorem compactLevi_apply (Z : GK.{0} J) (k : Points B) (v : Z.V) :
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    Z.compactAction k v =
      RationalComodule.atPoint k.ofConv (Representations.coaction (P := Q.leviPair) Z) v := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact (LinearMap.congr_fun (DFunLike.congr_fun
    (Representations.action_coaction (P := Q.leviPair) Z) k) v).symm.trans
    ((L).action_apply (Representations.coaction (P := Q.leviPair) Z) k v)

/-- The coordinate and group conditions describe the identical sesquilinear form. -/
theorem isLeviForm_iff (Z : GK.{0} J) (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) :
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    IsLeviForm C Z b ↔
      ∃ d : Representations.InvariantHermitianForm (P := Q.leviPair) Z γ, d.toForm = b ∧ d.toForm.Nondegenerate := by
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  constructor
  · rintro ⟨hs, hn, hl, hk⟩
    refine ⟨⟨b, hs, hl, ?_⟩, rfl, hn⟩
    intro k v w
    exact (congrArg₂ (fun x y : Z.V ↦ b x y)
      (compactLevi_apply C Z ((γ).coordinate.point k) v).symm
      (compactLevi_apply C Z k w).symm).trans (hk k v w)
  · rintro ⟨d, rfl, hn⟩
    refine ⟨d.hermitian, hn, d.lieInvariant, ?_⟩
    intro k v w
    exact (congrArg₂ (fun x y : Z.V ↦ d.toForm x y)
      (compactLevi_apply C Z ((γ).coordinate.point k) v) (compactLevi_apply C Z k w)).trans
        (d.compactInvariant k v w)

/-- Nondegenerate invariant Hermitian forms exist on both objects or on neither. -/
def HermitianCorrespondence (Y : HC.{0} H) (W : HC.{0} J) : Prop :=
  (∃ h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ, JointForm (P := P) R (ambientJoint C Y) h) ↔
    ∃ b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ, IsLeviForm C W.obj b

/-- One common scalar compares the two forms for all dominant shifted
types. The maps take values in the specified subspace of the given object. -/
def SignatureComparison (Y : HC.{0} H) (W : HC.{0} J) (μ ξ : C.Weight) (image : Submodule ℂ Y.obj.V) : Prop :=
  ∀ (h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ) (b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ),
    JointForm (P := P) R (ambientJoint C Y) h → IsLeviForm C W.obj b →
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (τ : LeviCompactType B) (Δ : C.Weight),
      W.obj.toJointRepresentation.ContainsType ((L).action τ.action) →
      C.IsLeviHighestWeight τ (ξ + Δ) → C.compactDominant (μ + Δ) →
      (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧
        Y.obj.toJointRepresentation.ContainsType ((R).action σ.action)) ∧
      ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
        ∃ e : BottomLayerFormEmbedding b h c
          (isotypic ((L).action τ.action) W.obj.compactAction)
          (isotypic ((R).action σ.action) Y.obj.compactAction),
          ∀ v, (e.map v : Y.obj.V) ∈ image

variable {μ a : C.Weight}

theorem hermitianCorrespondence_iff (Y : HC.{0} H) (T : PresentationDatum C Y μ a) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    HermitianCorrespondence C Y (realizeLevi C T.inducing T.harishChandra) ↔
      JointHermiticity (C := C) (μ := μ) (a := a) Y T := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  unfold HermitianCorrespondence JointHermiticity
  refine iff_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨d, _, hd⟩ := (isLeviForm_iff C T.inducing b).mp hb
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d.toForm, (isLeviForm_iff C T.inducing _).mpr ⟨d, rfl, hd⟩⟩

set_option maxHeartbeats 600000 in
theorem signatureComparison_iff (Y : HC.{0} H) (T : PresentationDatum C Y μ a) (image : Submodule ℂ Y.obj.V) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    SignatureComparison C Y (realizeLevi C T.inducing T.harishChandra) μ T.lowestWeight image ↔
      JointSignatures (C := C) (μ := μ) (a := a) Y T image := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  constructor
  · intro hs h b hh hb
    exact hs h b.toForm hh ((isLeviForm_iff C T.inducing _).mpr ⟨b, rfl, hb⟩)
  · intro hs h b hh hb
    obtain ⟨d, rfl, hd⟩ := (isLeviForm_iff C T.inducing b).mp hb
    exact hs h d hh hd

end ClassicalFPP.ABPTV
