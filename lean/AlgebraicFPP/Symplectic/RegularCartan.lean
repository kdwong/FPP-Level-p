import AlgebraicFPP.Symplectic.Orbit
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.Weights.Chain

/-! Regular elements of Cartan subalgebras and their conjugacy. -/

noncomputable section
open LieAlgebra LieModule MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2500

namespace ClassicalFPP.InnerConjugacy
open CommonPoint

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
variable (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]

/-- The regular elements in this Cartan subalgebra, viewed inside g. -/
def regularSet : Set g :=
  {x | ∃ v : H, (∀ α : H.root, α.val v ≠ 0) ∧ v.val = x}

/-- The Cartan directions and the infinitesimal inner orbit span g at
every regular point of H. -/
theorem span_regular (v : H) (hv : ∀ α : H.root, α.val v ≠ 0)
    (B : Submodule ℂ g) (hB : H.toSubmodule ≤ B)
    (hY : ∀ Y : g, IsNilpotent (ad ℂ g Y) → ⁅Y,v.val⁆ ∈ B) : B = ⊤ := by
  have h := congrArg LieSubmodule.toSubmodule
    (iSup_genWeightSpace_eq_top' ℂ H g)
  rw [LieSubmodule.iSup_toSubmodule] at h
  apply top_unique
  change (⊤ : LieSubmodule ℂ H g).toSubmodule ≤ B
  rw [← h]
  apply iSup_le
  intro α Y hy
  change Y ∈ rootSpace H α at hy
  by_cases hα : α.IsZero
  · rw [(Weight.coe_eq_zero_iff α).mpr hα, rootSpace_zero_eq] at hy
    exact hB hy
  have ha := hv ⟨α,by simpa [LieSubalgebra.root] using hα⟩
  have hn := isNilpotent_ad_of_mem_rootSpace H
    (mt (Weight.coe_eq_zero_iff α).mp hα) hy
  have hb := B.neg_mem (hY Y hn)
  have he : ⁅v.val,Y⁆ = α v • Y := IsKilling.lie_eq_smul_of_mem_rootSpace hy v
  rw [← lie_skew, he, neg_neg] at hb
  exact (B.smul_mem_iff ha).mp hb

/-- The centralizer in g of a regular element of H is precisely H. -/
theorem regular_centralizer {x : g} (hx : x ∈ regularSet H) (z : g) :
    z ∈ H ↔ ⁅x,z⁆ = 0 := by
  obtain ⟨v,hv,rfl⟩ := hx
  constructor
  · intro hz
    exact congrArg Subtype.val (trivial_lie_zero H H v ⟨z,hz⟩)
  · let W : LieSubmodule ℂ H g := {
      toSubmodule := LinearMap.ker (ad ℂ g v.val)
      lie_mem := by
        intro y b hb
        change ⁅v.val,b⁆ = 0 at hb
        change ⁅v.val,⁅y.val,b⁆⁆ = 0
        have e : ⁅v.val,y.val⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H v y)
        rw [leibniz_lie,e,hb,zero_lie,lie_zero,add_zero] }
    suffices he : W.toSubmodule ≤ H.toSubmodule from fun h ↦ he (show z ∈ W from h)
    have hd := congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := W))
    rw [hd, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α b hb ↦ ?_
    change ⁅v.val,b⁆ = 0 ∧ b ∈ rootSpace H α at hb
    by_cases hα : α.IsZero
    · have hb' := hb.2
      rw [(Weight.coe_eq_zero_iff α).mpr hα, rootSpace_zero_eq] at hb'
      exact hb'
    have ha := hv ⟨α,by simpa [LieSubalgebra.root] using hα⟩
    have he : ⁅v.val,b⁆ = α v • b := IsKilling.lie_eq_smul_of_mem_rootSpace hb.2 v
    have h0 := (smul_eq_zero.mp (he.symm.trans hb.1)).resolve_left ha
    rw [h0]
    exact H.zero_mem

/-- The regular elements form a nonempty principal open subset of H
as soon as H is equipped with a regular element. -/
theorem regular_reachable (v : H) (hv : ∀ α : H.root, α.val v ≠ 0) :
    Reachable (regularSet H) v.val ⊤ := by
  classical
  let I := Fin (Module.finrank ℂ H)
  let B := Module.finBasis ℂ H
  let e : H ≃ₗ[ℂ] (I → ℂ) := B.equivFun
  let F (b : I → ℂ) := (e.symm b).val
  have he (L : Module.Dual ℂ H) : ∃ p : MvPolynomial I ℂ,
      ∀ b, eval b p = L (e.symm b) := by
    refine ⟨∑ i, X i * C (L (B i)),fun b ↦ ?_⟩
    have hb : ∑ i, b i • B i = e.symm b := B.equivFun_symm_apply b |>.symm
    rw [← hb, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, eval_X, eval_C, map_smul]; rfl
  choose p hp using fun α : H.root ↦ he α.val.toLinear
  apply Reachable.full (A := H.toSubmodule) _ (span_regular H v hv)
  refine ⟨I,inferInstance,F,∏ α, p α,?_,?_,?_,?_⟩
  · intro L
    exact he (L.comp H.toSubmodule.subtype)
  · intro h
    have h0 := congrArg (eval (e v)) h
    rw [map_prod, map_zero] at h0
    exact (Finset.prod_ne_zero_iff.mpr fun α _ ↦ by
      rw [hp,e.symm_apply_apply]
      exact hv α) h0
  · intro b hb
    rw [map_prod, Finset.prod_ne_zero_iff] at hb
    refine ⟨F b,LieEquiv.refl,⟨e.symm b,fun α ↦ ?_,rfl⟩,FixesCenter.refl,rfl⟩
    have hα := hb α (Finset.mem_univ α)
    rw [hp] at hα
    exact hα
  · intro a ha
    let u : H := ⟨a,ha⟩
    refine ⟨fun t ↦ e (v + t • u), ?_⟩
    simp only [F, e.symm_apply_apply]
    have hc := ((Arc.const ℂ v).add (Arc.line u)).map H.toSubmodule.subtype
    rw [add_zero, zero_add] at hc
    exact hc

/-- Any two Cartan subalgebras equipped with regular elements are carried
to one another by an automorphism fixing the enveloping center. -/
theorem cartan_conjugacy (J : LieSubalgebra ℂ g) [J.IsCartanSubalgebra]
    (v : H) (hv : ∀ α : H.root, α.val v ≠ 0)
    (w : J) (hw : ∀ β : J.root, β.val w ≠ 0) :
    ∃ f : g ≃ₗ⁅ℂ⁆ g, H.map f.toLieHom = J ∧ FixesCenter f := by
  obtain ⟨x,y,f,hx,hy,hf,he⟩ := (regular_reachable H v hv).conjugate (regular_reachable J w hw)
  refine ⟨f,?_,hf⟩
  ext z
  rw [LieSubalgebra.mem_map, regular_centralizer J hy, ← he]
  constructor
  · rintro ⟨a,ha,rfl⟩
    change ⁅f x, f a⁆ = 0
    rw [← LieEquiv.map_lie, (regular_centralizer H hx a).mp ha, map_zero]
  · intro h
    refine ⟨f.symm z,(regular_centralizer H hx _).mpr ?_,f.apply_symm_apply z⟩
    apply f.injective
    change f ⁅x,f.symm z⁆ = f 0
    rw [LieEquiv.map_lie, f.apply_symm_apply,h,map_zero]

end ClassicalFPP.InnerConjugacy
