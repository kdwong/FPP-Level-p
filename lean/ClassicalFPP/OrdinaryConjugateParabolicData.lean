import ClassicalFPP.OrdinaryOppositeTransport
import ClassicalFPP.PairCharacterPullbackSum
import ClassicalFPP.RationalComoduleProduct

/-! Normalized ordinary inducing data on the Cartan-conjugate parabolic. -/

noncomputable section

set_option maxHeartbeats 1200000
set_option autoImplicit false
set_option maxRecDepth 4096

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : AlgebraicPair A g} {L : AlgebraicPair B l}
  (N : NormalizedData P L) (D' : LieSubalgebra ℂ g)

local notation "R" => N.parabolicData
local notation "D" => N.parabolicData.parabolic

variable (p : (↥D') ≃ₗ⁅ℂ⁆ ↥N.parabolicData.parabolic)

/-- The adjoint coaction and compact tangent on the conjugate parabolic
are transported by the given parabolic equivalence. -/
def conjugateParabolicPair : AlgebraicPair B D' where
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
def conjugateParabolicWithLevi : NormalizedData P L := by
  let Q := N.conjugateParabolicPair D' p
  let hI := N.conjugateParabolicPair_inclusion D' p
  let hA := N.conjugateParabolicPair_adjoint D' p
  let F := PairModule.restrictLieFunctor p.toLieHom hI hA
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
  refine ⟨{
    parabolic := D'
    ambientPair := N.parabolicData.ambientPair
    compact := (R).compact
    parabolicPair := Q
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
    ambient_bracket := (R).ambient_bracket },
    (N.halfDensity).pullbackAlong p.toLieHom hI hA, N.compact_trivial, fun x ↦ N.halfTrace (p x)⟩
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
  · change j.rTensor B ∘ₗ (R).radical.coact = N.parabolicData.ambientPair.adjoint.coact ∘ₗ j
    dsimp only [j]
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, (R).radical_adjoint,
      ← LinearMap.comp_assoc, hea, LinearMap.comp_assoc]
  · intro x v
    change ↥((R).radical.V) at v
    change e ((R).radicalEmbedding ((R).radical.action (p x) v)) =
      ⁅x.val, e ((R).radicalEmbedding v)⁆
    have h := congrArg e ((R).radical_action (p x) v)
    rw [e.map_lie, ← he x, e.apply_symm_apply] at h
    exact h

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

section ChangeSplit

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

local notation "N'" => (N.conjugateParabolicWithLevi D' p e a he hei hea hai haa)

/-- Conjugating the split projection and the continuous parameter gives
the original continuous differential pulled back to the new parabolic. -/
def conjugateSplitData {H : Type u} [AddCommGroup H] [Module ℂ H]
    (S : SplitData N H) (t : H ≃ₗ[ℂ] H) : SplitData N' H where
  projection := t.toLinearMap.comp (S.projection.comp p.toLinearEquiv.toLinearMap)
  projection_surjective := t.surjective.comp (S.projection_surjective.comp p.surjective)
  character ν := N.conjugateParameter D' p (S.character (ν.comp t.toLinearMap))
  compact_trivial ν := S.compact_trivial (ν.comp t.toLinearMap)
  differential ν x := S.differential (ν.comp t.toLinearMap) (p x)

/-- Evaluation determines the compact-conjugacy isomorphism for the
transported split character, with the same inducing object whenever
the coefficient intertwines the Levi action under conjugation. -/
theorem exists_conjugateSplitIso {H : Type u} [AddCommGroup H] [Module ℂ H]
    (S : SplitData N H) (t : H ≃ₗ[ℂ] H) (ν : Module.Dual ℂ H)
    (Z : PairModule.{u} L) (U : Z.V ≃ₗ[ℂ] Z.V)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk : ∀ (X : PairModule.{u} P) v,
      TensorProduct.map LinearMap.id (R).compact.coordinate.toCoalgHom.toLinearMap
        (X.coact (atPoint k.ofConv X.coaction v)) =
      TensorProduct.map (atPoint k.ofConv X.coaction) (R).compact.coordinate.toCoalgHom.toLinearMap
        (X.coact v))
    (hkx : ∀ x : D', atPoint k.ofConv P.adjoint x.val = (p x).val)
    (hU : Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor B).comp Z.coact)
    (hLie : ∀ y v, U (Z.action y v) = Z.action (a y) (U v)) :
    let S' := N.conjugateSplitData D' p e a he hei hea hai haa S t
    let χ := S.character ν
    let χ' := S'.character (ν.comp t.symm.toLinearMap)
    let X := (N.parameterFunctor χ hP).obj Z
    ∃ E : X ≅ ((N').parameterFunctor χ' hP).obj Z,
      ((N').parameterEvaluation hP χ' Z).comp (PairModule.linearMap E.hom) =
        U.toLinearMap.comp ((N.parameterEvaluation hP χ Z).comp (atPoint k.ofConv X.coaction)) := by
  intro S' χ χ' X
  have hd (x : D') : χ.differential (p x) = χ'.differential x := by
    have h₁ : χ.differential (p x) = ν (S.projection (p x)) := S.differential ν (p x)
    have h₂ := S'.differential (ν.comp t.symm.toLinearMap) x
    change χ'.differential x = ν (t.symm (t (S.projection (p x)))) at h₂
    rw [t.symm_apply_apply] at h₂
    exact h₁.trans h₂.symm
  have hD := N.halfDensity_eq_of_conjugate_kernel N' e.symm p he (by
    intro x
    change (R).projection (p x) = 0 ↔ a ((R).projection (p x)) = 0
    constructor
    · intro h
      exact h.symm ▸ a.map_zero
    · intro h
      exact a.injective (h.trans (a.map_zero).symm))
  apply N.exists_parameterIso_of_restricted_conjugacy N' hP χ Z χ' Z k rfl p hkx U _ _ hk
  · intro x z
    let z₀ : Z.V := z
    let z₁ : Z.V := U z₀
    let y := (R).projection (p x)
    let c : ℂ := N.halfDensity.differential (p x) + χ.differential (p x)
    let d : ℂ := (N').halfDensity.differential x + χ'.differential x
    have h₁ := congrArg (fun v : Z.V ↦ U v) (N.parameterFibre_action χ Z (p x) z₀)
    have h₂ : (pairCharacterTwist χ' ((N').inflationFunctor.obj Z)).action x z₁ =
        Z.action (a y) z₁ + d • z₁ := (N').parameterFibre_action χ' Z x z₁
    have h₃ : c = d := congrArg₂ (· + ·) (hD x) (hd x)
    exact h₁.trans ((by rw [map_add, map_smul, hLie, h₃] :
      U (Z.action y z₀ + c • z₀) = Z.action (a y) z₁ + d • z₁).trans h₂.symm)
  · have h₁ := N.parameterFibre_coaction_eq χ Z (S.compact_trivial _)
    have h₂ := (N').parameterFibre_coaction_eq χ' Z (S'.compact_trivial _)
    exact (congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact.comp U.toLinearMap) h₂).trans
      (hU.trans (congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦
        (U.toLinearMap.rTensor B).comp c.coact) h₁.symm))

end ChangeSplit

/-- With both the parabolic and its inducing data transported, the
algebraic induction comparison preserves the inducing coefficient. -/
theorem exists_parameterIso_conjugate
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter (R).parabolicPair) (Z : PairModule.{u} L)
    (hA₀ : AlgebraicPointsSeparate A) (k : WithConv (A →ₐ[ℂ] ℂ))
    (hk₀ : ∀ q, k * q = q * k) (hkθ : ∀ x, atPoint k.ofConv P.adjoint x = θ x)
    (hχ : (χ.value : B) = 1) :
    let N' := N.conjugateParabolic D' p θ hθ hp hk ha
    let χ' := N.conjugateParameter D' p χ
    let S := (N.parameterFunctor χ hP).obj Z
    let S' := ((N').parameterFunctor χ' hP).obj Z
    ∃ E : S ≅ S', ((N').parameterEvaluation hP χ' Z).comp (PairModule.linearMap E.hom) =
      (N.parameterEvaluation hP χ Z).comp (atPoint k.ofConv S.coaction) := by
  intro N' χ' S S'
  have hχ' : (χ'.value : B) = 1 := hχ
  obtain ⟨E, hE⟩ := N.exists_parameterIso_of_central_conjugacy N' hP χ Z χ' Z
    hA₀ k hk₀ rfl p (fun x ↦ (hkθ x.val).trans (hp x)) (LinearEquiv.refl ℂ Z.V)
    (fun _ _ ↦ rfl) (by
      have h₁ := N.parameterFibre_coaction_eq χ Z hχ
      have h₂ := (N').parameterFibre_coaction_eq χ' Z hχ'
      let c₀ : Z.V →ₗ[ℂ] Z.V ⊗[ℂ] B :=
        (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coact
      let c₁ : Z.V →ₗ[ℂ] Z.V ⊗[ℂ] B :=
        (pairCharacterTwist χ' ((N').inflationFunctor.obj Z)).coact
      change c₁.comp LinearMap.id = (LinearMap.id : Z.V →ₗ[ℂ] Z.V).rTensor B ∘ₗ c₀
      calc
        _ = c₁ := LinearMap.comp_id c₁
        _ = c₀ := congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact) (h₂.trans h₁.symm)
        _ = _ := by rw [LinearMap.rTensor_id, LinearMap.id_comp])
  exact ⟨E, hE.trans (LinearMap.id_comp _)⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
