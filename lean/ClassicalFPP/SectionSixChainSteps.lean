import AlgebraicFPP.UnitaryChainSigns
import ClassicalFPP.SectionSixChainSeparation
import ClassicalFPP.SectionSixMovingLines

/-! Ordered signed spectral chains through a specified Cartan coordinate. -/

noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ} {F : UnitarySignatureContext P p q}
  {d : UnitaryBlockDatum p q} {H : (F.representation d).InvariantHermitianForm F.conjugation}
  {s : ℝ} {ι : Type*} {v : ι → ℝ}

/-- Every prescribed occurrence of a signed spectral value belongs to a
chain with gaps at most one. Selecting representatives of equal values
retains that occurrence and gives an injection into the original Cartan. -/
theorem chain_steps (L : F.ChainSigns) (hd : d.IsValid) (hc : d.IsFundamental)
    (norm : F.Normalized d H) (hn : ∀ ε i j, ¬ F.DirectionalWitness d H ε i j)
    (pos : ∀ k, s < (d.block k).content)
    (incl : ∀ x ∈ d.spectrum, ∃ j, v j = x - s)
    (i : ι) (hi : v i + s ∈ d.spectrum) :
    ∃ (n : ℕ) (e : Fin (n + 1) ↪ ι), i ∈ Set.range e ∧ (∃ j, 0 < v (e j)) ∧
      ∀ j : Fin n, |v (e j.succ) - v (e j.castSucc)| ≤ 1 := by
  let E := d.signedCoordinateList.toFinset
  have mem (x : ℝ) : x ∈ E ↔ x ∈ d.spectrum :=
    List.mem_toFinset.trans (d.mem_signedCoordinateList_iff x)
  have choose (x : E) : ∃ j, v j = x.val - s ∧ (x.val = v i + s → j = i) := by
    by_cases h : x.val = v i + s
    · exact ⟨i, by rw [h, add_sub_cancel_right], fun _ ↦ rfl⟩
    obtain ⟨j, hj⟩ := incl _ ((mem _).mp x.property)
    exact ⟨j, hj, fun h' ↦ (h h').elim⟩
  choose f hf pick using choose
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    have hx := hf x
    rw [eq, hf] at hx
    exact (sub_left_inj.mp hx).symm
  let n := E.card - 1
  have hn' : E.card = n + 1 := by
    have := Finset.card_pos.mpr (show E.Nonempty from ⟨_, (mem _).mpr hi⟩)
    dsimp [n]
    omega
  let a := E.orderIsoOfFin hn'
  let t : Fin (n + 1) → ℝ := fun j ↦ a j
  have spec (x : ℝ) : x ∈ d.spectrum ↔ ∃ j, t j = x := by
    constructor
    · intro hx
      let y : E := ⟨x, (mem _).mpr hx⟩
      exact ⟨a.symm y, congrArg Subtype.val (a.apply_symm_apply y)⟩
    rintro ⟨j, rfl⟩
    exact (mem _).mp (a j).property
  have step := F.spectral_steps_le_one_of_no_directional_witness L.fundamental
    d H hd hc norm.1 norm.2.1 norm.2.2 hn t a.monotone spec
  let e : Fin (n + 1) ↪ ι := ⟨f ∘ a, inj.comp a.injective⟩
  have ev (j) : v (e j) = t j - s := hf (a j)
  refine ⟨n, e, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := (spec _).mp hi
    exact ⟨j, pick _ hj⟩
  · let k : Fin d.length := ⟨0, hc.1⟩
    obtain ⟨x, hx, le⟩ := upper_coordinate hd k
    obtain ⟨j, hj⟩ := (spec x).mp hx
    exact ⟨j, by rw [ev, hj]; exact sub_pos.mpr ((pos k).trans_le le)⟩
  intro j
  rw [ev, ev, sub_sub_sub_cancel_right]
  exact step j

end ClassicalFPP.SectionSix
