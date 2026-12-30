import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneTensorBasis
import AlgebraicFPP.RealPlaneStrings

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SectionFour.RealPlane
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (e : Module.Basis (Fin n → Bool × ℕ) ℂ V)

def signedBasis : Module.Basis (PlaneSigns n × (Fin n → ℕ)) ℂ V :=
  e.reindex (tensorIndex n).symm

theorem signedBasis_apply (s : PlaneSigns n) (a : Fin n → ℕ) :
    signedBasis e (s,a) = e (tensorIndex n (s,a)) := by
  simp [signedBasis]

/-- Action of a traceless matrix in a single plane, with all other
entries of the tensor fixed. -/
def term (u : Fin n → Bool × ℕ) (i : Fin n) (k : ℕ) (X : planeLie) : V :=
  Finsupp.linearCombination ℂ (fun w ↦ e (Function.update u i w))
    (planeDiscreteLieAction k X (planeDiscreteBasis (u i).1 (u i).2))

theorem term_mem (s : PlaneSigns n) (a : Fin n → ℕ) (i : Fin n)
    (k : ℕ) (X : planeLie) :
    term e (tensorIndex n (s,a)) i k X ∈
      Submodule.span ℂ (Set.range fun b ↦ signedBasis e (s,b)) := by
  apply lie_on_string
  intro j
  rw [planeDiscreteBasis,Finsupp.linearCombination_single,one_smul,tensorIndex_update]
  apply Submodule.subset_span
  exact ⟨Function.update a i j,signedBasis_apply e s _⟩

theorem term_cartan (s : PlaneSigns n) (a : Fin n → ℕ) (i : Fin n)
    (k : ℕ) (z : ℂ) :
    term e (tensorIndex n (s,a)) i k (z • planeH) =
      ((z * s.val i) * ((k : ℂ) + 2 * a i)) • signedBasis e (s,a) := by
  let u := tensorIndex n (s,a)
  have hw : planeDiscreteWeight k (u i).1 (u i).2 =
      s.val i * ((k : ℂ) + 2 * a i) := by
    rw [← sign_tensorIndex s a i]
    change planeDiscreteWeight k (u i).1 (a i) = sign (u i).1 * _
    cases (u i).1 <;> simp [planeDiscreteWeight,sign]
  change term e u i k (z • planeH) = _
  rw [term, map_smul, planeDiscreteLieAction_H, LinearMap.smul_apply, planeDiscreteH_basis,
    map_smul,map_smul,hw,planeDiscreteBasis,Finsupp.linearCombination_single,
    one_smul, Prod.mk.eta, Function.update_eq_self, smul_smul, ← mul_assoc, signedBasis_apply]

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
