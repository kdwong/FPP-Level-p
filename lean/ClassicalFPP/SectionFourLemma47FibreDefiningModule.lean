import ClassicalFPP.CentralActionEigenspace
import ClassicalFPP.SectionFourLemma47LieFibres
import ClassicalFPP.SectionFourLemma47LeviPair
import ClassicalFPP.SectionFourOriginalDefiningPair
import ClassicalFPP.PairSubquotients
import ClassicalFPP.SectionFourLemma47CompactHopf

/-! The defining representations on the individual split eigenspaces. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups Module TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (d : Fin n → ℝ)

local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "Q" => lemma47SplitAmbientPair d
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "M" => lemma47SplitLeviPair d
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "H" => ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)
local notation "e" => symplecticComplexification (I := Fin n)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) d
local notation "V" => (Fin n ⊕ Fin n) → ℂ

local instance : Module.Flat ℂ B :=
  @Module.Flat.of_free ℂ B _ _ _ (Module.Free.of_divisionRing ℂ B)

/-- The original defining joint module restricted to the actual split Levi. -/
def lemma47SplitLeviDefiningModule : Representations (M) :=
  Representations.inflate (L).incl (lemma47SplitLeviPair_inclusion d) (lemma47SplitLeviPair_adjoint d)
    (Representations.restrictCompact (lemma47SplitCompactPairRestriction d)
      (originalSymplecticDefiningGKModule n))

local notation "X" => lemma47SplitLeviDefiningModule d

private def splitLeviElement : L :=
  ⟨H, (lemma47SplitLeviMatrixLie_iff_commute d ((e) H)).mpr (by
    rw [lemma47ComplexSplitElement_matrix d])⟩

private theorem splitLeviElement_central (x : L) : ⁅splitLeviElement d, x⁆ = 0 := by
  have h := (lemma47SplitLeviMatrixLie_iff_commute d ((e) x.val)).mp x.property
  rw [← lemma47ComplexSplitElement_matrix d] at h
  apply Subtype.ext
  apply (e).injective
  apply Subtype.ext
  change ((e) ⁅H, x.val⁆).val = ((e) (0 : g)).val
  rw [LieEquiv.map_lie, map_zero]
  exact sub_eq_zero.mpr h.eq.symm

private theorem splitLeviElement_fixed :
    (M).adjoint.coact (splitLeviElement d) = splitLeviElement d ⊗ₜ[ℂ] (1 : B) := by
  apply Module.Flat.rTensor_preserves_injective_linearMap (L).incl.toLinearMap Subtype.val_injective
  have h := LinearMap.congr_fun (lemma47SplitLeviPair_adjoint d) (splitLeviElement d)
  change (L).incl.toLinearMap.rTensor B ((M).adjoint.coact (splitLeviElement d)) =
    (Q).adjoint.coact H at h
  rw [h, LinearMap.rTensor_tmul, lemma47SplitAmbientPair_adjoint_fixes_split d]
  rfl

private def splitDefiningStableSubmodule (a : ℝ) : (X).StableSubmodule :=
  Representations.centralActionEigenspace (X) (splitLeviElement d)
    (splitLeviElement_central d) (splitLeviElement_fixed d) a

/-- The defining representation on the eigenspace of a specified split value. -/
def lemma47SplitFibreDefiningModule (a : ℝ) : Representations (M) :=
  (splitDefiningStableSubmodule d a).asGK

private theorem splitDefiningStableSubmodule_support (a : ℝ) (v : V) :
    v ∈ (splitDefiningStableSubmodule d a).carrier ↔ ∀ i, w i ≠ a → v i = 0 := by
  let _ := (X).coaction
  rw [show v ∈ (splitDefiningStableSubmodule d a).carrier ↔
    (X).action (splitLeviElement d) v = (a : ℂ) • v from
      OrdinaryInduction.mem_fixedActionEigenspace (X) (splitLeviElement d)
        (splitLeviElement_fixed d) (a : ℂ) v]
  have hm : (X).action (splitLeviElement d) v =
      (Matrix.diagonal (fun i ↦ algebraMap ℝ ℂ (w i))).mulVec v := by
    change Matrix.toLinAlgEquiv' ((e) H).val v = _
    rw [lemma47ComplexSplitElement_matrix d]
    rfl
  rw [hm]
  constructor
  · intro h i hi
    have hz := congrFun h i
    rw [Matrix.mulVec_diagonal] at hz
    change algebraMap ℝ ℂ (w i) * v i = algebraMap ℝ ℂ a * v i at hz
    have hprod : (algebraMap ℝ ℂ (w i) - algebraMap ℝ ℂ a) * v i = 0 := by
      rw [sub_mul, hz, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_left
      (sub_ne_zero.mpr (fun hh ↦ hi (Complex.ofReal_injective hh)))
  · intro h
    funext i
    rw [Matrix.mulVec_diagonal]
    change algebraMap ℝ ℂ (w i) * v i = algebraMap ℝ ℂ a * v i
    by_cases hi : w i = a
    · rw [hi]
    · rw [h i hi, mul_zero, mul_zero]

/-- Restriction of the defining vectors to the axes of the split
eigenspace is a linear isomorphism. -/
def lemma47SplitFibreDefiningEquiv (a : ℝ) :
    (lemma47SplitFibreDefiningModule d a).V ≃ₗ[ℂ] (lemma47SplitFibre d a → ℂ) := by
  classical
  let U := splitDefiningStableSubmodule d a
  let f : U.asGK.V →ₗ[ℂ] (lemma47SplitFibre d a → ℂ) :=
    { toFun := fun v i ↦ v.val i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro u v h
    apply Subtype.ext
    funext i
    by_cases hi : w i = a
    · exact congrFun h ⟨i, hi⟩
    · exact ((splitDefiningStableSubmodule_support d a u.val).mp u.property i hi).trans
        (((splitDefiningStableSubmodule_support d a v.val).mp v.property i hi).symm)
  · intro v
    let v₀ (i : Fin n ⊕ Fin n) := if hi : w i = a then v ⟨i, hi⟩ else 0
    have hv₀ := (splitDefiningStableSubmodule_support d a v₀).mpr (fun _ hi ↦ dif_neg hi)
    refine ⟨⟨v₀, hv₀⟩, ?_⟩
    funext i
    exact dif_pos i.property


/-- In the split eigenspace coordinates the Lie action is the
corresponding matrix block of the original defining action. -/
theorem lemma47SplitFibreDefiningEquiv_action (a : ℝ) (x : L)
    (v : (lemma47SplitFibreDefiningModule d a).V) :
    lemma47SplitFibreDefiningEquiv d a ((lemma47SplitFibreDefiningModule d a).action x v) =
      (lemma47SplitFibreLieHom d a x).mulVec (lemma47SplitFibreDefiningEquiv d a v) := by
  classical
  let R := ((e) x.val).val
  let v₀ : V := v.val
  have hv : ∀ i, w i ≠ a → v₀ i = 0 :=
    (splitDefiningStableSubmodule_support d a v₀).mp v.property
  funext i
  change (R.mulVec v₀) i.val =
    ∑ k : lemma47SplitFibre d a, R i.val k.val * v₀ k.val
  change (∑ k, R i.val k * v₀ k) = _
  let U := Finset.univ.filter (fun k ↦ w k = a)
  have hU (k : Fin n ⊕ Fin n) : k ∈ U ↔ w k = a := by simp [U]
  calc
    (∑ k, R i.val k * v₀ k) = ∑ k ∈ U, R i.val k * v₀ k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hk
      rw [hv k (fun he ↦ hk ((hU k).mpr he)), mul_zero]
    _ = _ := Finset.sum_subtype U hU (fun k ↦ R i.val k * v₀ k)


/-- The standard basis of the defining split eigenspace. -/
def lemma47SplitFibreDefiningBasis (a : ℝ) :
    Basis (lemma47SplitFibre d a) ℂ (lemma47SplitFibreDefiningModule d a).V :=
  (Pi.basisFun ℂ (lemma47SplitFibre d a)).map (lemma47SplitFibreDefiningEquiv d a).symm

private theorem fibreDefiningBasis_inclusion (a : ℝ) (i : lemma47SplitFibre d a) :
    (splitDefiningStableSubmodule d a).inclusion (lemma47SplitFibreDefiningBasis d a i) =
      Pi.basisFun ℂ (Fin n ⊕ Fin n) i.val := by
  let E := lemma47SplitFibreDefiningEquiv d a
  let v := lemma47SplitFibreDefiningBasis d a i
  have hE : E v = Pi.basisFun ℂ (lemma47SplitFibre d a) i := by
    change E (E.symm (Pi.basisFun ℂ (lemma47SplitFibre d a) i)) = _
    exact E.apply_symm_apply _
  funext k
  change v.val k = (Pi.basisFun ℂ (Fin n ⊕ Fin n) i.val) k
  by_cases hk : w k = a
  · have he := congrFun hE ⟨k, hk⟩
    change v.val k = (Pi.basisFun ℂ (lemma47SplitFibre d a) i) ⟨k, hk⟩ at he
    rw [he]
    by_cases h : i.val = k
    · have h' : i = ⟨k, hk⟩ := Subtype.ext h
      simp [Pi.basisFun_apply, h']
    · have h' : i ≠ (⟨k, hk⟩ : lemma47SplitFibre d a) := fun h' ↦ h (congrArg Subtype.val h')
      simp [Pi.basisFun_apply, h, h']
  · have hn : i.val ≠ k := fun he ↦ hk (he ▸ i.property)
    have hz := (splitDefiningStableSubmodule_support d a v.val).mp v.property k hk
    rw [hz]
    simp [Pi.basisFun_apply, hn]

private theorem fibreDefiningBasis_coord (a : ℝ) (i : lemma47SplitFibre d a) :
    (lemma47SplitFibreDefiningBasis d a).coord i =
      ((Pi.basisFun ℂ (Fin n ⊕ Fin n)).coord i.val).comp
        (splitDefiningStableSubmodule d a).inclusion := by
  let b := lemma47SplitFibreDefiningBasis d a
  apply b.ext
  intro j
  change b.coord i (b j) =
    (Pi.basisFun ℂ (Fin n ⊕ Fin n)).coord i.val ((splitDefiningStableSubmodule d a).inclusion (b j))
  rw [fibreDefiningBasis_inclusion d a j]
  by_cases h : i = j
  · subst j
    simp [Basis.coord_apply, Basis.repr_self]
  · have hv : i.val ≠ j.val := fun he ↦ h (Subtype.ext he)
    simp [Basis.coord_apply, Basis.repr_self, h, hv]

private theorem splitDefining_coact :
    (X).coact =
      (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V)
        (lemma47SplitCompactComplexRestriction d).toCoalgHom.toLinearMap).comp
        (definingMatrixCoact (compactComplexDefiningMatrix n)) := by
  have hc : (originalSymplecticDefiningGKModule n).coaction =
      compactSymplecticDefiningRepresentation n := by
    unfold originalSymplecticDefiningGKModule
    exact Representations.coaction_ofCoefficients _ _ _ _
  unfold lemma47SplitLeviDefiningModule
  rw [Representations.inflate_coact, Representations.restrictCompact_coact]
  unfold Representations.coact
  rw [hc]
  rfl

/-- The rational coefficient matrix of the defining eigenspace is the
submatrix of the universal compact defining matrix on that eigenspace. -/
theorem lemma47SplitFibreDefiningBasis_coefficients (a : ℝ) :
    letI := (lemma47SplitFibreDefiningModule d a).coaction
    coefficientMatrix (C := B) (lemma47SplitFibreDefiningBasis d a) =
      (lemma47SplitCompactDefiningMatrix d).submatrix
        (Subtype.val : lemma47SplitFibre d a → Fin n ⊕ Fin n) Subtype.val := by
  let U := splitDefiningStableSubmodule d a
  let b := lemma47SplitFibreDefiningBasis d a
  let b₀ := Pi.basisFun ℂ (Fin n ⊕ Fin n)
  let _ : TauCeti.Comodule ℂ B (lemma47SplitFibreDefiningModule d a).V :=
    (lemma47SplitFibreDefiningModule d a).coaction
  ext i j
  rw [coefficientMatrix_apply, matrixCoefficient_def]
  change TensorProduct.lid ℂ B ((b.coord i).rTensor B (U.asGK.coact (b j))) =
    lemma47SplitCompactDefiningMatrix d i.val j.val
  have h := LinearMap.congr_fun U.inclusion_intertwines.2 (b j)
  change (X).coact (U.inclusion (b j)) =
    U.inclusion.rTensor B (U.asGK.coact (b j)) at h
  rw [fibreDefiningBasis_coord d a i, LinearMap.rTensor_comp_apply]
  change TensorProduct.lid ℂ B ((b₀.coord i.val).rTensor B
      (U.inclusion.rTensor B (U.asGK.coact (b j)))) = _
  have hb : U.inclusion (b j) = b₀ j.val := fibreDefiningBasis_inclusion d a j
  rw [← h, hb, splitDefining_coact]
  let ρ := (lemma47SplitCompactComplexRestriction d).toCoalgHom.toLinearMap
  change TensorProduct.lid ℂ B ((b₀.coord i.val).rTensor B
      (TensorProduct.map LinearMap.id ρ (definingMatrixCoact (compactComplexDefiningMatrix n) (b₀ j.val)))) =
    (lemma47SplitCompactComplexRestriction d) (compactComplexDefiningMatrix n i.val j.val)
  rw [definingMatrixCoact_basis]
  simp [b₀, map_sum, TensorProduct.map_tmul, LinearMap.rTensor_tmul, Basis.coord_apply,
    Pi.basisFun_repr, Pi.single_apply, ρ]
  rcases hi : i.val with i₀ | i₀ <;> simp
  all_goals rfl

end ClassicalFPP.SectionFour
