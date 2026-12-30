import ClassicalFPP.SectionFiveExchangePlaneEmbedding
import ClassicalFPP.SectionFiveQuaternionicComplexification

/-! Relabelling the defining matrices of the two quaternionic symplectic signatures. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour
open scoped TensorProduct Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.RowSwap

attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "I[" p "," q "]" => Fin p ⊕ Fin q
local notation "Idx[" p "," q "]" => (I[p,q]) ⊕ (I[p,q])
local notation "ε[" p "," q "]" => signaturePlaneSign (Fin p) (Fin q)
local notation "E[" p "," q "]" => quaternionicSymplecticComplexification (ε[p,q])
  (signaturePlaneSign_square _ _)
local notation "g[" p "," q "]" => quaternionicSymplecticRealLie (ε[p,q])
local notation "G[" p "," q "]" => ℂ ⊗[ℝ] g[p,q]
local notation "e" => Equiv.sumComm (Fin q) (Fin p)
local notation "σ" => symplecticCoordinateReindex (S := ℂ) (e)


local notation "H[" p "," q "]" => doubledRealForm (Matrix.diagonal (ε[p,q]))
local notation "HC[" p "," q "]" => (H[p,q]).map (algebraMap ℝ ℂ)

/-- The signature matrix changes by the scalar $-1$. -/
theorem signature : (σ) (HC[q,p]) = -(HC[p,q]) := by
  rw [quaternionicSignatureForm_complex,quaternionicSignatureForm_complex]
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with ((i|j)|(i|j)) <;>
      simp [symplecticCoordinateReindex, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
        signaturePlaneSign]
  · let f := (Equiv.sumCongr (e) (e)).symm
    change diagonal _ (f i) (f j) = (-diagonal _) i j
    rw [diagonal_apply_ne _ (f.injective.ne hij),Matrix.neg_apply,diagonal_apply_ne _ hij,neg_zero]

theorem real_matrix (X : Matrix (Idx[q,p]) (Idx[q,p]) ℂ) :
    (σ) (unitarySignatureConjugation (H[q,p]) X) =
      unitarySignatureConjugation (H[p,q]) ((σ) X) := by
  change (σ) (-(HC[q,p]) * star X * (HC[q,p])) = -(HC[p,q]) * star ((σ) X) * (HC[p,q])
  have hs : (σ) (star X) = star ((σ) X) := rfl
  rw [map_mul,map_mul,map_neg,signature,hs,neg_neg,mul_neg,neg_mul,neg_mul]

def lie : (G[q,p]) ≃ₗ⁅ℂ⁆ (G[p,q]) :=
  (E[q,p]).trans ((symplecticCoordinateLieEquiv (e)).trans (E[p,q]).symm)

theorem matrix (x : G[q,p]) :
    ((E[p,q]) (lie p q x)).val = (σ) ((E[q,p]) x).val := by
  change ((E[p,q]) ((E[p,q]).symm (symplecticCoordinateLieEquiv (e) ((E[q,p]) x)))).val = _
  rw [LieEquiv.apply_symm_apply,symplecticCoordinateLieEquiv_val]

theorem entry (x : G[q,p]) (i j : I[q,p]) :
    ((E[p,q]) (lie p q x)).val (.inl ((e) i)) (.inl ((e) j)) =
      ((E[q,p]) x).val (.inl i) (.inl j) := by
  rw [matrix]
  change ((E[q,p]) x).val (.inl ((e).symm ((e) i))) (.inl ((e).symm ((e) j))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem real_lie (x : G[q,p]) :
    lie p q (complexificationConjugation (g[q,p]) x) =
      complexificationConjugation (g[p,q]) (lie p q x) := by
  apply (E[p,q]).injective
  apply Subtype.ext
  change ((E[p,q]) (lie p q (complexificationConjugation (g[q,p]) x))).val =
    ((E[p,q]) (complexificationConjugation (g[p,q]) (lie p q x))).val
  rw [matrix,quaternionicSymplecticComplexification_conjugation,
    quaternionicSymplecticComplexification_conjugation,matrix,real_matrix]

end ClassicalFPP.SectionFive.RowSwap
