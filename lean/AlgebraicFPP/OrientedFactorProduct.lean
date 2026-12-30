import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeLocalFactors
import ClassicalFPP.SectionSixRankOne

/-! The complementary product in Section 6, evaluated on a compact type. -/
noncomputable section
open Representation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionThree
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  {K T : Type} [Group K] [AddCommGroup T] [Module ℂ T]
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K T} {t : ℝ}

/-- The successive multiplicity spaces need have neither the same dimension
nor a chosen basis. The product retains the specified order of the roots. -/
theorem MovingFactors.product (n : ℕ) :
    ∀ {V : Fin (n + 1) → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (f : ∀ i : Fin n, V i.castSucc →ₗ[ℂ] V i.succ),
      (∀ i, R.MovingFactors I α β τ t (f i)) →
      R.MovingFactors I α β τ t (multiplicityFactorProduct n (V := V) f) := by
  induction n with
  | zero =>
    intro V _ _ f _
    exact MovingFactors.change (LinearEquiv.refl ℂ (V 0))
  | succ n ih =>
    intro V _ _ f h
    exact MovingFactors.comp
      (ih (V := fun i ↦ V i.castSucc) (fun i ↦ f i.castSucc) (fun i ↦ h i.castSucc))
      (h (Fin.last n))

/-- In a compact realization of a standard intertwiner, the equivalences at
the two ends act by postcomposition. Only the local factors require tests. -/
theorem MovingFactors.of_standard
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {η : Representation ℂ K U} {ω : Representation ℂ K W}
    {C : η.IntertwiningMap ω} (D : StandardIntertwinerFactorization.{0} C)
    (h : letI := D.space_add; letI := D.space_module
      ∀ j, R.MovingFactors I α β τ t (IntertwiningMap.llcomp τ _ _ (D.factor j))) :
    R.MovingFactors I α β τ t (IntertwiningMap.llcomp τ η ω C) := by
  letI := D.space_add
  letI := D.space_module
  rw [D.comp_eq, multiplicityMap_comp, multiplicityMap_comp,
    standardIntertwinerProduct_on_multiplicity]
  exact MovingFactors.comp
    (MovingFactors.comp (MovingFactors.change (multiplicityPostEquiv τ D.start))
      (MovingFactors.product D.length (V := fun i ↦ τ.IntertwiningMap (D.action i))
        (fun i ↦ IntertwiningMap.llcomp τ _ _ (D.factor i)) h))
    (MovingFactors.change (multiplicityPostEquiv τ D.finish))

end ClassicalFPP.SectionSix.IntegralDatum
