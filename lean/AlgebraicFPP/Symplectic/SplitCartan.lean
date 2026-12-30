import SharedGK.Modules.Basic

/-! Real line and plane parameters for the split symplectic group. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- Real quasi-split Cartan data. A plane is labelled by the absolute
compact parameter and the real character of the determinant. The
unpaired compact coordinates are signed. The line characters are
recorded before tensoring by the character of Proposition 4.2. -/
structure RealFineSupport where
  single : Multiset ℝ
  planes : Multiset (ℝ × ℝ)
  lines : Multiset (Bool × ℝ)
  regular : ∀ x ∈ single, -x ∉ single
  positive : ∀ z ∈ planes, 0 < z.1
  dominant : ∀ z ∈ planes, 0 ≤ z.2

namespace RealFineSupport

variable (d : RealFineSupport)

def compact : Multiset ℝ :=
  d.single + (d.planes.map Prod.fst + (d.planes.map Prod.fst).map Neg.neg) +
    Multiset.replicate d.lines.card 0

/-- Absolute compact and infinitesimal coordinates on nonzero blocks. -/
def blocks : Multiset (ℝ × ℝ) :=
  d.single.map (fun x ↦ (|x|, |x|)) + d.planes.map (fun z ↦ (z.1, |z.2 + z.1|)) +
    d.planes.map (fun z ↦ (z.1, |z.2 - z.1|))

def restrict (F : ℝ → ℝ) : RealFineSupport where
  single := d.single.filter (fun x ↦ F x = 0)
  planes := d.planes.filter (fun z ↦ F z.1 = 0)
  lines := d.lines
  regular x hx hn := d.regular x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hn).1
  positive z hz := d.positive z (Multiset.mem_filter.mp hz).1
  dominant z hz := d.dominant z (Multiset.mem_filter.mp hz).1

def dual : RealFineSupport where
  single := d.single.map Neg.neg
  planes := d.planes
  lines := d.lines
  regular x hx hn := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp hn
    exact d.regular y hy (neg_injective he ▸ hz)
  positive := d.positive
  dominant := d.dominant

/-- The restrictions of the compact and continuous differentials to the
Cartan axes. A conjugate pair has opposite compact entries and a common
split entry. -/
def cartan : Multiset (ℝ × ℝ) :=
  d.single.map (fun x ↦ (x, 0)) + d.planes + d.planes.map (fun z ↦ (-z.1, z.2)) +
    d.lines.map (fun z ↦ (0, z.2))

/-- The infinitesimal character on the fine Levi in a signed Weyl
frame. Here ρ is the nilradical half-sum. -/
def FineCharacter {n : ℕ} (c : Fin n → ℝ) (ξ ρ : Fin n → ℂ) : Prop :=
  ∃ ν : Fin n → ℝ, d.cartan = Finset.univ.val.map (fun i ↦ (c i, ν i)) ∧
    ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ), ∀ i,
      |ε i| = 1 ∧ c (σ i) = ε i * c i ∧
      (ξ (σ i)).re = ε i * (c i + ν i) - (ρ (σ i)).re

/-- The product of two fine inducing characters in the compact
coordinates of the two factors. The coordinates include the compact
half-sum shifts from the ambient group. -/
def Product {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) (d₁ d₂ : RealFineSupport) : Prop :=
  d.single = d₁.single + d₂.single ∧ d.planes = d₁.planes + d₂.planes ∧
    d.lines = d₁.lines + d₂.lines ∧ d₁.compact = Finset.univ.val.map u ∧
    d₂.compact = Finset.univ.val.map v

/-- The signed coordinates after putting the compact entry first on the
positive side of its absolute-content fibre. A plane of exponent t
contributes a+t and a-t at the same positive content a. -/
def signedBlocks : Multiset (ℝ × ℝ) :=
  d.single.map (fun x ↦ (|x|, |x|)) + d.planes.map (fun z ↦ (z.1, z.1 + z.2)) +
    d.planes.map (fun z ↦ (z.1, z.1 - z.2))

theorem blocks_eq_signed :
    d.blocks = d.signedBlocks.map (fun z ↦ (z.1, |z.2|)) := by
  unfold blocks signedBlocks
  simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,abs_abs]
  apply congrArg₂ (· + ·)
  · apply congrArg (_ + ·)
    exact Multiset.map_congr rfl fun z _ ↦ by rw [add_comm]
  · exact Multiset.map_congr rfl fun z _ ↦ by rw [abs_sub_comm]

theorem single_in_compact {x : ℝ} (hx : x ∈ d.single) : x ∈ d.compact :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hx)))

end RealFineSupport
end ClassicalFPP.SectionFour
