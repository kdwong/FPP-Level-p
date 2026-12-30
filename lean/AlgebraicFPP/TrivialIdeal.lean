import AlgebraicFPP.StrictLowering

/-! Triviality on a compact ideal whose Cartan kills the highest vector. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.HighestVector
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]


variable [LieModule.IsIrreducible ℂ L V]

/-- The annihilator of a Lie ideal in an irreducible module is either
zero or the entire module. -/
theorem ideal_kills_of_vector (A : LieIdeal ℂ L) (v : V) (hv : v ≠ 0)
    (ha : ∀ X ∈ A, ⁅X,v⁆ = 0) : ∀ X ∈ A, ∀ w : V, ⁅X,w⁆ = 0 := by
  let M : LieSubmodule ℂ L V :=
    { carrier := {w | ∀ X ∈ A, ⁅X,w⁆ = 0}
      zero_mem' := fun X _ ↦ lie_zero X
      add_mem' := by
        intro a b ha hb X hx
        rw [lie_add,ha X hx,hb X hx,add_zero]
      smul_mem' := by
        intro c a h X hx
        rw [lie_smul,h X hx,smul_zero]
      lie_mem := by
        intro Y w hw X hx
        have he := leibniz_lie Y X w
        rw [hw X hx,lie_zero,hw _ (A.lie_mem hx),zero_add] at he
        exact he.symm }
  have ht : M = ⊤ := (eq_bot_or_eq_top M).resolve_left (by
    intro h
    have hm : v ∈ M := ha
    rw [h,LieSubmodule.mem_bot] at hm
    exact hv hm)
  intro X hx w
  have hw : w ∈ M := by rw [ht]; exact LieSubmodule.mem_top _
  exact hw X hx

/-- Let the Cartan element H give a triangular decomposition. Suppose
the nonnegative eigenspaces of the ideal kill the highest vector.
Then the entire ideal acts trivially. -/
theorem ideal_kills (H : L) (n b : LieSubalgebra ℂ L)
    (hs : n.toSubmodule ⊔ b.toSubmodule = ⊤) (hn : n.toSubmodule ≤ below H 0)
    (r₀ : ℂ) (v : V) (hv : v ≠ 0) (he : ⁅H,v⁆ = r₀ • v)
    (hb : ∀ X ∈ b, ∃ t : ℂ, ⁅X,v⁆ = t • v)
    (A : LieIdeal ℂ L) (ha : (⨆ z : ℂ, (toEnd ℂ L A H).eigenspace z) = ⊤)
    (hz : ∀ X ∈ A, ∀ z : ℂ, 0 ≤ z.re → ⁅H,X⁆ = z • X → ⁅X,v⁆ = 0) :
    ∀ X ∈ A, ∀ w : V, ⁅X,w⁆ = 0 := by
  let f : A →ₗ[ℂ] V :=
    ((toEnd ℂ L V).toLinearMap.flip v).comp A.toSubmodule.subtype
  have hS : LinearMap.range f ≤ below H r₀ := by
    apply LinearMap.range_le_iff_comap.mpr
    apply top_unique
    rw [← ha]
    refine iSup_le fun z X hx ↦ ?_
    have hx' : ⁅H,(X : L)⁆ = z • (X : L) :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
    change ⁅(X : L),v⁆ ∈ below H r₀
    rcases lt_or_ge z.re 0 with hneg|hpos
    · exact lower H X v z r₀ r₀ hx' he hneg le_rfl
    rw [hz X X.property z hpos hx']
    exact Submodule.zero_mem _
  have hstab : ∀ Y ∈ b, ∀ w ∈ LinearMap.range f, ⁅Y,w⁆ ∈ LinearMap.range f := by
    rintro Y hY _ ⟨X,rfl⟩
    obtain ⟨c,hc⟩ := hb Y hY
    refine ⟨⁅Y,X⁆ + c • X,?_⟩
    rw [map_add,map_smul]
    change ⁅⁅Y,(X : L)⁆,v⁆ + c • ⁅(X : L),v⁆ = ⁅Y,⁅(X : L),v⁆⁆
    rw [leibniz_lie,hc,lie_smul]
  have hbot := lower_stable_eq_bot H n b hs hn r₀ v hv he _ hS hstab
  refine ideal_kills_of_vector A v hv (fun X hx ↦ ?_)
  have hm : f ⟨X,hx⟩ ∈ LinearMap.range f := LinearMap.mem_range_self f _
  rw [hbot,Submodule.mem_bot] at hm
  exact hm

end ClassicalFPP.HighestVector
