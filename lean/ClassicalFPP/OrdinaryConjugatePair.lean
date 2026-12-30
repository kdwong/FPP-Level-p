import ClassicalFPP.LieEquivPresentation
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.OrdinaryOppositeTransport
import ClassicalFPP.PairCharacterPullbackSum
import ClassicalFPP.RationalComoduleProduct

/-! Normalized ordinary inducing data on the Cartan-conjugate parabolic. -/

noncomputable section

set_option maxHeartbeats 480000
set_option autoImplicit false
set_option maxRecDepth 4096

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (D' : LieSubalgebra ℂ g)

local notation "R" => N.parabolicData
local notation "D" => N.parabolicData.parabolic

variable (p : (↥D') ≃ₗ⁅ℂ⁆ ↥N.parabolicData.parabolic)

/-- The adjoint coaction and compact tangent on the conjugate parabolic
are transported by the given parabolic equivalence. -/
def conjugateParabolicPair : GKCoordinates B D' where
  inclusion := (LieEquiv.toLieHom p.symm).comp (R).parabolicPair.inclusion
  adjoint := RationalComodule.transport (R).parabolicPair.adjoint p.toLinearEquiv

private theorem conjugateParabolicPair_inclusion :
    p.toLieHom.comp (N.conjugateParabolicPair D' p).inclusion = (R).parabolicPair.inclusion := by
  apply LieHom.ext
  intro t
  change p (p.symm ((R).parabolicPair.inclusion t)) = (R).parabolicPair.inclusion t
  exact p.apply_symm_apply _

private theorem conjugateParabolicPair_adjoint :
    (p.toLinearEquiv.toLinearMap.rTensor B).comp (N.conjugateParabolicPair D' p).adjoint.coact =
      (R).parabolicPair.adjoint.coact.comp p.toLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  change p.toLinearEquiv.rTensor B ((p.toLinearEquiv.rTensor B).symm
     ((R).parabolicPair.adjoint.coact (p x))) = (R).parabolicPair.adjoint.coact (p x)
  exact (p.toLinearEquiv.rTensor B).apply_symm_apply _

instance conjugateParabolicPresentation : (N.conjugateParabolicPair D' p).Presentation :=
  (inferInstance : (R).parabolicPair.Presentation).ofLieEquiv _ p
    (N.conjugateParabolicPair_inclusion D' p) (N.conjugateParabolicPair_adjoint D' p)

variable (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ)
    (hp : ∀ x : D', θ x.val = (p x).val)
    (hk : ∀ t : AlgebraicGroupLieAlgebra ℂ B,
      θ (N.parabolicData.ambientPair.inclusion t) = N.parabolicData.ambientPair.inclusion t)
    (ha : (θ.toLinearEquiv.toLinearMap.rTensor B).comp
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B) =
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B).comp θ.toLinearEquiv.toLinearMap)

section ChangeLevi

variable (e : g ≃ₗ⁅ℂ⁆ g) (a : l ≃ₗ⁅ℂ⁆ l)
    (he : ∀ x : D', e.symm x.val = (p x).val)
    (hei : ∀ t : AlgebraicGroupLieAlgebra ℂ B,
      e (N.parabolicData.ambientPair.inclusion t) = N.parabolicData.ambientPair.inclusion t)
    (hea : (e.toLinearEquiv.toLinearMap.rTensor B).comp
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B) =
      (N.parabolicData.ambientPair.adjoint.coact : g →ₗ[ℂ] g ⊗[ℂ] B).comp e.toLinearEquiv.toLinearMap)
    (hai : ∀ t, a (L.inclusion t) = L.inclusion t)
    (haa : (a.toLinearEquiv.toLinearMap.rTensor B).comp L.adjoint.coact =
      L.adjoint.coact.comp a.toLinearEquiv.toLinearMap)

/-- Conjugation from the old parabolic to the new one, while retaining
the actual inclusion of the Levi. The new retraction is obtained by
conjugating both its source and its target. -/
def conjugateRelativeData : RelativeNormalizedInductionData P L := by
  let Q := N.conjugateParabolicPair D' p
  let hI := N.conjugateParabolicPair_inclusion D' p
  let hA := N.conjugateParabolicPair_adjoint D' p
  let F := Representations.restrictLieFunctor p.toLieHom hI hA
  let j := e.toLinearEquiv.toLinearMap.comp (R).radicalEmbedding
  have hp' (x : D) : e x.val = (p.symm x).val := by
    have h := congrArg e (he (p.symm x))
    rw [e.apply_symm_apply, p.apply_symm_apply] at h
    exact h.symm
  have hker (x : D') : a ((R).projection (p x)) = 0 ↔ (R).projection (p x) = 0 := by
    constructor
    · intro h
      exact a.injective (h.trans (a.map_zero).symm)
    · intro h
      exact h.symm ▸ a.map_zero
  refine {
    parabolic := D'
    ambientPair := N.parabolicData.ambientPair
    ambientPresentation := (R).ambientPresentation
    compact := (R).compact
    parabolicPair := Q
    parabolicPresentation := N.conjugateParabolicPresentation D' p
    parabolic_inclusion := ?_
    parabolic_adjoint := ?_
    projection := a.toLieHom.comp ((R).projection.comp p.toLieHom)
    projection_inclusion := ?_
    projection_adjoint := ?_
    radical := F.obj (R).radical
    radical_finite := (R).radical_finite
    radicalEmbedding := j
    radical_injective := e.injective.comp (R).radical_injective
    radical_range := ?_
    radical_adjoint := ?_
    radical_action := ?_
    ambient_bracket := (R).ambient_bracket }
  · apply LieHom.ext
    intro t
    change (p.symm ((R).parabolicPair.inclusion t)).val = N.parabolicData.ambientPair.inclusion t
    rw [← hp']
    have ht : ((R).parabolicPair.inclusion t).val = N.parabolicData.ambientPair.inclusion t :=
      DFunLike.congr_fun (R).parabolic_inclusion t
    rw [ht, hei]
  · have hj : D'.incl.toLinearMap = e.toLinearEquiv.toLinearMap.comp
        ((D).incl.toLinearMap.comp p.toLinearEquiv.toLinearMap) := by
      apply LinearMap.ext
      intro x
      exact (congrArg Subtype.val (p.symm_apply_apply x)).symm.trans (hp' (p x)).symm
    apply LinearMap.ext
    intro x
    rw [hj]
    simp only [LinearMap.rTensor_comp, LinearMap.comp_apply]
    have h₁ := LinearMap.congr_fun hA x
    have h₂ := LinearMap.congr_fun (R).parabolic_adjoint (p x)
    have h₃ := LinearMap.congr_fun hea ((D).incl (p x))
    simp only [LinearMap.comp_apply] at h₁ h₂ h₃
    rw [h₁]
    exact (congrArg (e.toLinearEquiv.toLinearMap.rTensor B) h₂).trans h₃
  · apply LieHom.ext
    intro t
    change a ((R).projection (p (p.symm ((R).parabolicPair.inclusion t)))) = L.inclusion t
    rw [p.apply_symm_apply]
    rw [show (R).projection ((R).parabolicPair.inclusion t) = L.inclusion t from
      DFunLike.congr_fun (R).projection_inclusion t, hai]
  · change (a.toLinearEquiv.toLinearMap.comp
      ((R).projection.toLinearMap.comp p.toLinearEquiv.toLinearMap)).rTensor B ∘ₗ
      Q.adjoint.coact = L.adjoint.coact ∘ₗ
        (a.toLinearEquiv.toLinearMap.comp ((R).projection.toLinearMap.comp p.toLinearEquiv.toLinearMap))
    apply LinearMap.ext
    intro x
    simp only [LinearMap.rTensor_comp, LinearMap.comp_apply]
    have h₁ := LinearMap.congr_fun hA x
    have h₂ := LinearMap.congr_fun (R).projection_adjoint (p x)
    have h₃ := LinearMap.congr_fun haa ((R).projection (p x))
    simp only [LinearMap.comp_apply] at h₁ h₂ h₃
    rw [h₁]
    exact (congrArg (a.toLinearEquiv.toLinearMap.rTensor B) h₂).trans h₃
  · ext y
    change (∃ v, e ((R).radicalEmbedding v) = y) ↔
      ∃ x : D', a ((R).projection (p x)) = 0 ∧ x.val = y
    constructor
    · rintro ⟨v, rfl⟩
      have hx : (R).radicalEmbedding v ∈ (R).projection.ker.toSubmodule.map (D).incl.toLinearMap := by
        rw [← (R).radical_range]
        exact ⟨v, rfl⟩
      obtain ⟨x, hx, hxv⟩ := hx
      exact ⟨p.symm x, (hker _).mpr (by rw [p.apply_symm_apply]; exact hx),
        (hp' x).symm.trans (congrArg e hxv)⟩
    · rintro ⟨x, hx, rfl⟩
      have hr : (p x).val ∈ LinearMap.range (R).radicalEmbedding := by
        rw [(R).radical_range]
        exact ⟨p x, (hker x).mp hx, rfl⟩
      obtain ⟨v, hv⟩ := hr
      exact ⟨v, (congrArg e hv).trans (by rw [hp', p.symm_apply_apply])⟩
  · have hc := Representations.restrictLieFunctor_coact p.toLieHom hI hA (R).radical
    change j.rTensor B ∘ₗ (F.obj (R).radical).coact = (R).ambientPair.adjoint.coact ∘ₗ j
    rw [hc]
    apply LinearMap.ext
    intro v
    dsimp only [j]
    rw [LinearMap.rTensor_comp]
    exact (congrArg (e.toLinearEquiv.toLinearMap.rTensor B)
      (LinearMap.congr_fun (R).radical_adjoint v)).trans
      (LinearMap.congr_fun hea ((R).radicalEmbedding v))
  · intro x v
    change ↥((R).radical.V) at v
    change e ((R).radicalEmbedding ((R).radical.action (p x) v)) =
      ⁅x.val, e ((R).radicalEmbedding v)⁆
    have h := congrArg e ((R).radical_action (p x) v)
    rw [e.map_lie, ← he x, e.apply_symm_apply] at h
    exact h

/-- The half-density pulls back because its differential is one half
of the trace of the restricted action on the same radical. -/
def conjugateParabolicWithLevi : NormalizedData P L where
  parabolicData := N.conjugateRelativeData D' p e a he hei hea hai haa
  halfDensity := (N.halfDensity).pullbackAlong p.toLieHom
    (N.conjugateParabolicPair_inclusion D' p) (N.conjugateParabolicPair_adjoint D' p)
  compact_trivial := N.compact_trivial
  halfTrace x := N.halfTrace (p x)

theorem conjugateParabolicWithLevi_compact :
    (N.conjugateParabolicWithLevi D' p e a he hei hea hai haa).parabolicData.compact.coordinate =
      (R).compact.coordinate := rfl

theorem conjugateParabolicWithLevi_projection (x : D') :
    (N.conjugateParabolicWithLevi D' p e a he hei hea hai haa).parabolicData.projection x =
      a ((R).projection (p x)) := rfl

end ChangeLevi

/-- Cartan conjugation on the parabolic, with the Levi retraction
valued in the original inducing pair. -/
def conjugateParabolic : NormalizedData P L := by
  have he (x : D') : θ.symm x.val = (p x).val := by
    apply θ.injective
    change θ (θ.symm x.val) = θ (p x).val
    rw [θ.apply_symm_apply, ← hp x, hθ x.val]
  exact N.conjugateParabolicWithLevi D' p θ (LieEquiv.refl : l ≃ₗ⁅ℂ⁆ l) he hk ha
    (fun _ ↦ rfl) (by
      change (LinearMap.id : l →ₗ[ℂ] l).rTensor B ∘ₗ L.adjoint.coact =
        L.adjoint.coact ∘ₗ LinearMap.id
      rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id])


/-- A character on the ordinary parabolic viewed on its conjugate. -/
def conjugateParameter (χ : PairCharacter (R).parabolicPair) :
    PairCharacter (N.conjugateParabolicPair D' p) :=
  χ.pullbackAlong p.toLieHom (N.conjugateParabolicPair_inclusion D' p)
    (N.conjugateParabolicPair_adjoint D' p)

end ClassicalFPP.OrdinaryInduction.NormalizedData
