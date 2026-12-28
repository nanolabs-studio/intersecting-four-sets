module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Reduction for intersecting families of quadruples with transversal number four.
The finite classification of the small kernels and links is a separate calculation. -/
namespace Nano.Four

variable {α : Type} [DecidableEq α] {F K H : Finset (Finset α)}
    {A B C E T U W P Q : Finset α} {x y z : α}

public structure Problem (F : Finset (Finset α)) : Prop where
  uniform : ∀ E ∈ F, E.card = 4
  intersects : ∀ E ∈ F, ∀ A ∈ F, ¬ Disjoint E A
  escape : ∀ U : Finset α, U.card ≤ 3 → ∃ E ∈ F, Disjoint E U

public def points (F : Finset (Finset α)) := F.biUnion id

public def deg (F : Finset (Finset α)) (x : α) := (F.filter (x ∈ ·)).card

public def without (F : Finset (Finset α)) (x : α) := F.filter (x ∉ ·)

public def hits (K : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ E ∈ K, ¬ Disjoint E T

public def noPair (K : Finset (Finset α)) : Prop :=
  ∀ U : Finset α, U.card ≤ 2 → ∃ E ∈ K, Disjoint E U

public def critical (K : Finset (Finset α)) : Prop :=
  noPair K ∧ ∀ E ∈ K, ∃ U : Finset α, U.card ≤ 2 ∧ Disjoint E U ∧ hits (K.erase E) U

public def inside (F : Finset (Finset α)) (W : Finset α) := F.filter (· ⊆ W)
public def outerEdges (F : Finset (Finset α)) (W : Finset α) := F.filter (fun E => ¬ E ⊆ W)
public def traces (F : Finset (Finset α)) (W : Finset α) :=
  (outerEdges F W).image (· ∩ W)

public theorem subset_points (he : E ∈ F) : E ⊆ points F :=
  fun _ hy => Finset.mem_biUnion.mpr ⟨E,he,hy⟩

#print axioms subset_points

public theorem maximum_point (h : Problem F) :
    ∃ x ∈ points F, ∀ y, deg F y ≤ deg F x := by
  obtain ⟨E,he,_⟩ := h.escape ∅ (by simp)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < E.card by rw [h.uniform E he]; decide)
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image (points F) (deg F) ⟨z,subset_points he hz⟩
  refine ⟨x,hx,fun y => ?_⟩
  by_cases hy : y ∈ points F
  · exact hmax y hy
  have hh : F.filter (y ∈ ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨hf,hu⟩ := Finset.mem_filter.mp ha
    exact hy (subset_points hf hu)
  simp [deg,hh]

#print axioms maximum_point

public theorem kernel (h : Problem F) (x : α) :
    ∃ K ⊆ F, x ∉ points K ∧ critical K := by
  classical
  have hh : noPair (without F x) := by
    intro U hu
    obtain ⟨E,he,hd⟩ := h.escape (insert x U) (by have := Finset.card_insert_le x U; omega)
    rw [Finset.disjoint_insert_right] at hd
    exact ⟨E,Finset.mem_filter.mpr ⟨he,hd.1⟩,hd.2⟩
  let S := (without F x).powerset.filter noPair
  have hn : without F x ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hh⟩
  obtain ⟨K,hk,hmin⟩ := Finset.exists_min_image S Finset.card ⟨_,hn⟩
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hk
  have ks := Finset.mem_powerset.mp hs
  refine ⟨K,ks.trans (Finset.filter_subset _ _),?_,hp,?_⟩
  · intro hm
    obtain ⟨E,he,hx⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_filter.mp (ks he)).2 hx
  intro E he
  have bad : ¬noPair (K.erase E) := by
    intro q
    exact (Finset.card_erase_lt_of_mem he).not_ge (hmin _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans ks),q⟩))
  unfold noPair at bad
  push Not at bad
  obtain ⟨U,hu,hc⟩ := bad
  refine ⟨U,hu,?_,hc⟩
  obtain ⟨A,ha,hd⟩ := hp U hu
  by_cases e : A = E
  · exact e ▸ hd
  exact False.elim (hc A (Finset.mem_erase.mpr ⟨e,ha⟩) hd)

#print axioms kernel



public theorem inner_hits (h : Problem F) (hk : K ⊆ F) (he : E ∈ F) :
    hits K (E ∩ points K) := by
  intro A ha
  obtain ⟨z,hz,hze⟩ := Finset.not_disjoint_iff.mp (h.intersects A (hk ha) E he)
  exact Finset.not_disjoint_iff.mpr ⟨z,hz,Finset.mem_inter.mpr ⟨hze,subset_points ha hz⟩⟩

#print axioms inner_hits

public theorem trace_size (h : Problem F) (hk : K ⊆ F) (hp : noPair K)
    (he : E ∈ outerEdges F (points K)) :
    (E ∩ points K).card = 3 ∧ (E \ points K).card = 1 := by
  obtain ⟨hf,hs⟩ := Finset.mem_filter.mp he
  have lower : (E ∩ points K).card > 2 := by
    by_contra! hh
    obtain ⟨A,ha,hd⟩ := hp _ hh
    exact inner_hits h hk hf A ha hd
  obtain ⟨z,hz,hn⟩ := Finset.not_subset.mp hs
  have pos := Finset.card_pos.mpr
    (show (E \ points K).Nonempty from ⟨z,Finset.mem_sdiff.mpr ⟨hz,hn⟩⟩)
  have size := Finset.card_sdiff_add_card_inter E (points K)
  rw [h.uniform E hf] at size
  omega

#print axioms trace_size

public theorem outside_unique (h : Problem F) (hk : K ⊆ F) (hp : noPair K)
    (he : E ∈ outerEdges F (points K)) (ha : A ∈ F)
    (hd : Disjoint A (E ∩ points K)) :
    A ∈ outerEdges F (points K) ∧ A \ points K = E \ points K ∧
      Disjoint (A ∩ points K) (E ∩ points K) := by
  have hf := (Finset.mem_filter.mp he).1
  obtain ⟨z,hz,hze⟩ := Finset.not_disjoint_iff.mp (h.intersects A ha E hf)
  have hn : z ∉ points K := fun hzK =>
    Finset.disjoint_left.mp hd hz (Finset.mem_inter.mpr ⟨hze,hzK⟩)
  have hao : A ∈ outerEdges F (points K) :=
    Finset.mem_filter.mpr ⟨ha,fun s => hn (s hz)⟩
  have single : ∀ B ∈ outerEdges F (points K), z ∈ B → B \ points K = {z} := by
    intro B hb hzb
    exact (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hzb,hn⟩))
      (by rw [(trace_size h hk hp hb).2,Finset.card_singleton])).symm
  exact ⟨hao,(single A hao hz).trans (single E he hze).symm,
    hd.mono_left Finset.inter_subset_left⟩

#print axioms outside_unique

public theorem trace_injection (h : Problem F) (hk : K ⊆ F) (hp : noPair K) :
    Set.InjOn (fun E => E ∩ points K) (↑(outerEdges F (points K))) := by
  intro E he A ha eq
  change E ∩ points K = A ∩ points K at eq
  obtain ⟨B,hb,hd⟩ := h.escape (E ∩ points K) ((trace_size h hk hp he).1.le)
  have e := (outside_unique h hk hp he hb hd).2.1
  rw [eq] at hd
  have a := (outside_unique h hk hp ha hb hd).2.1
  have sub := e.symm.trans a
  ext z
  by_cases hz : z ∈ points K
  · have aux : z ∈ E ∩ points K ↔ z ∈ A ∩ points K := by rw [eq]
    simpa [hz] using aux
  · have aux : z ∈ E \ points K ↔ z ∈ A \ points K := by rw [sub]
    simpa [hz] using aux

#print axioms trace_injection

public theorem partners (h : Problem F) (hk : K ⊆ F) (hp : noPair K)
    (ht : T ∈ traces F (points K)) :
    T ⊆ points K ∧ T.card = 3 ∧ hits K T ∧
      ∃ U ∈ traces F (points K), Disjoint U T := by
  obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp ht
  have size := (trace_size h hk hp he).1
  obtain ⟨A,ha,hd⟩ := h.escape _ size.le
  obtain ⟨ho,_,hs⟩ := outside_unique h hk hp he ha hd
  exact ⟨Finset.inter_subset_right,size,inner_hits h hk (Finset.mem_filter.mp he).1,
    _,Finset.mem_image.mpr ⟨A,ho,rfl⟩,hs⟩

#print axioms partners

public theorem inside_hits (h : Problem F) (hk : K ⊆ F)
    (he : E ∈ inside F (points K)) :
    E ⊆ points K ∧ E.card = 4 ∧ hits K E ∧ hits (traces F (points K)) E := by
  obtain ⟨hf,hs⟩ := Finset.mem_filter.mp he
  refine ⟨hs,h.uniform E hf,fun A ha => h.intersects A (hk ha) E hf,?_⟩
  intro T ht
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨z,hz,hze⟩ := Finset.not_disjoint_iff.mp
    (h.intersects A (Finset.mem_filter.mp ha).1 E hf)
  exact Finset.not_disjoint_iff.mpr ⟨z,Finset.mem_inter.mpr ⟨hz,hs hze⟩,hze⟩

#print axioms inside_hits



public theorem count_split (h : Problem F) (hk : K ⊆ F) (hp : noPair K) :
    (traces F (points K)).card + (inside F (points K)).card = F.card := by
  unfold traces inside
  rw [Finset.card_image_of_injOn (trace_injection h hk hp)]
  exact (Nat.add_comm _ _).trans (Finset.card_filter_add_card_filter_not (· ⊆ points K))

#print axioms count_split

public theorem degree_le (h : Problem F) (hk : K ⊆ F) (hp : noPair K)
    (hx : x ∉ points K) (hm : ∀ y, deg F y ≤ deg F x) (y : α) :
    deg F y ≤ (traces F (points K)).card := by
  unfold traces
  rw [Finset.card_image_of_injOn (trace_injection h hk hp)]
  refine (hm y).trans (Finset.card_le_card ?_)
  intro E he
  obtain ⟨hf,hxe⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hf,fun hs => hx (hs hxe)⟩

#print axioms degree_le

public theorem incidence_count (F : Finset (Finset α)) (W : Finset α) :
    ∑ y ∈ W, deg F y = ∑ E ∈ F, (E ∩ W).card := by
  calc
    _ = ∑ y ∈ W, ∑ E ∈ F, (if y ∈ E then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter]
      simp [deg]
    _ = ∑ E ∈ F, ∑ y ∈ W, (if y ∈ E then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro E _
      rw [← Finset.sum_filter]
      have hh : W.filter (· ∈ E) = E ∩ W := by ext; simp [and_comm]
      rw [hh]
      simp

#print axioms incidence_count

public theorem four_times (h : Problem F) (hk : K ⊆ F) (hp : noPair K) :
    (∑ y ∈ points K, deg F y) + (traces F (points K)).card = 4 * F.card := by
  unfold traces
  rw [incidence_count,Finset.card_image_of_injOn (trace_injection h hk hp)]
  have hs : (outerEdges F (points K)).card =
      ∑ E ∈ F, (if ¬ E ⊆ points K then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    simp [outerEdges]
  rw [hs,← Finset.sum_add_distrib,Nat.mul_comm]
  apply Finset.sum_const_nat
  intro E he
  by_cases hv : E ⊆ points K
  · rw [ite_eq_right (not_not.mpr hv),Finset.inter_eq_left.mpr hv,h.uniform E he]
  · have ho : E ∈ outerEdges F (points K) := Finset.mem_filter.mpr ⟨he,hv⟩
    rw [ite_eq_left hv,(trace_size h hk hp ho).1]

#print axioms four_times

public theorem average_bound (h : Problem F) (hk : K ⊆ F) (hp : noPair K)
    (hx : x ∉ points K) (hm : ∀ y, deg F y ≤ deg F x) :
    4 * F.card ≤ ((points K).card + 1) * (traces F (points K)).card := by
  rw [← four_times h hk hp,Nat.add_mul,one_mul]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _y ∈ points K, (traces F (points K)).card :=
      Finset.sum_le_sum (fun y _ => degree_le h hk hp hx hm y)
    _ = _ := by simp

#print axioms average_bound

public theorem point_bound (h : Problem F) (hk : K ⊆ F) (hp : noPair K)
    (hx : x ∉ points K) (hm : ∀ y, deg F y ≤ deg F x)
    (hh : inside F (points K) ⊆ H) (y : α) :
    F.card ≤ (traces F (points K)).card + (without (traces F (points K)) y).card +
      (without H y).card := by
  let G := without F y
  have dis : (G.filter (· ⊆ points K)).card +
      (G.filter (fun E => ¬ E ⊆ points K)).card = G.card :=
    Finset.card_filter_add_card_filter_not _
  have s : G.filter (· ⊆ points K) ⊆ without H y := by
    intro E he
    obtain ⟨hg,hs⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hh (Finset.mem_filter.mpr ⟨hf,hs⟩),hn⟩
  have sub : outerEdges G (points K) ⊆ outerEdges F (points K) := by
    intro E he
    obtain ⟨hg,hs⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1,hs⟩
  have e : (outerEdges G (points K)).card ≤ (without (traces F (points K)) y).card := by
    refine Finset.card_le_card_of_injOn (fun E => E ∩ points K) ?_
      ((trace_injection h hk hp).mono sub)
    intro E he
    have hg := (Finset.mem_filter.mp he).1
    have hn := (Finset.mem_filter.mp hg).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨E,sub he,rfl⟩,
      fun hmem => hn (Finset.mem_inter.mp hmem).1⟩
  have tt : deg F y + G.card = F.card :=
    Finset.card_filter_add_card_filter_not (y ∈ ·)
  have := degree_le h hk hp hx hm y
  have hh' := Finset.card_le_card s
  unfold outerEdges at e
  omega

#print axioms point_bound



public noncomputable def compatible (K L : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact ((points K).powersetCard 4).filter (fun E => hits K E ∧ hits L E)

public theorem compatible_contains (h : Problem F) (hk : K ⊆ F) :
    inside F (points K) ⊆ compatible K (traces F (points K)) := by
  classical
  intro E he
  obtain ⟨hs,hc,ha,hb⟩ := inside_hits h hk he
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hs,hc⟩,ha,hb⟩

#print axioms compatible_contains

public structure Passes (K L : Finset (Finset α)) (m : ℕ) : Prop where
  quad : ∀ E ∈ K, E.card = 4
  cross : ∀ E ∈ K, ∀ A ∈ K, ¬ Disjoint E A
  core : critical K
  short : ∀ T ∈ L, T ⊆ points K ∧ T.card = 3 ∧ hits K T ∧ ∃ U ∈ L, Disjoint U T
  average : 4 * m ≤ ((points K).card + 1) * L.card
  size : m ≤ L.card + (compatible K L).card
  degrees : ∀ y ∈ points K, m ≤ L.card + (without L y).card +
    (without (compatible K L) y).card

public theorem reduction (h : Problem F) (hl : 42 ≤ F.card) :
    ∃ K ⊆ F, Passes K (traces F (points K)) 42 ∧
      F.card = (traces F (points K)).card + (inside F (points K)).card ∧
      inside F (points K) ⊆ compatible K (traces F (points K)) := by
  obtain ⟨x,_,hm⟩ := maximum_point h
  obtain ⟨K,hk,hx,hc⟩ := kernel h x
  have sp := count_split h hk hc.1
  have ci := compatible_contains h hk
  refine ⟨K,hk,?_,sp.symm,ci⟩
  refine ⟨fun E he => h.uniform E (hk he),
    fun E he A ha => h.intersects E (hk he) A (hk ha),hc,
    fun _ ht => partners h hk hc.1 ht,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_left 4 hl).trans (average_bound h hk hc.1 hx hm)
  · exact hl.trans (sp.symm.le.trans (Nat.add_le_add_left (Finset.card_le_card ci) _))
  · exact fun y _ => hl.trans (point_bound h hk hc.1 hx hm ci y)

#print axioms reduction

public theorem exact_if_tight (h : Problem F) (hk : K ⊆ F) (hp : noPair K) (hl : 42 ≤ F.card)
    (ht : (traces F (points K)).card + (compatible K (traces F (points K))).card ≤ 42) :
    F.card = 42 ∧ inside F (points K) = compatible K (traces F (points K)) := by
  have sp := count_split h hk hp
  have sub := compatible_contains h hk
  have := Finset.card_le_card sub
  exact ⟨by omega,Finset.eq_of_subset_of_card_le sub (by omega)⟩

#print axioms exact_if_tight

/- A connected disjointness graph: each nonempty subset closed under
following a disjoint pair is the whole vertex set. -/
public def joined (L : Finset (Finset α)) : Prop :=
  ∀ R ⊆ L, R.Nonempty →
    (∀ T ∈ R, ∀ U ∈ L, Disjoint T U → U ∈ R) → L ⊆ R

public theorem outside_constant (h : Problem F) (hk : K ⊆ F) (hp : noPair K)
    (hc : joined (traces F (points K))) (he : E ∈ outerEdges F (points K))
    (ha : A ∈ outerEdges F (points K)) :
    A \ points K = E \ points K := by
  let W := points K
  let R := ((outerEdges F W).filter (fun B => B \ W = E \ W)).image (· ∩ W)
  have incl : R ⊆ traces F W := by
    intro P hP
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hP
    exact Finset.mem_image.mpr ⟨B,(Finset.mem_filter.mp hb).1,rfl⟩
  have hn : R.Nonempty := ⟨E ∩ W,
    Finset.mem_image.mpr ⟨E,Finset.mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩
  have hall : traces F W ⊆ R := by
    refine hc R incl hn ?_
    intro T ht U hu hd
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨C,hcc,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hbo,hbe⟩ := Finset.mem_filter.mp hb
    have d : Disjoint C (B ∩ W) := by
      apply Finset.disjoint_left.mpr
      intro z hz hzb
      exact Finset.disjoint_left.mp hd hzb (Finset.mem_inter.mpr ⟨hz,(Finset.mem_inter.mp hzb).2⟩)
    have eq := (outside_unique h hk hp hbo (Finset.mem_filter.mp hcc).1 d).2.1
    exact Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr ⟨hcc,eq.trans hbe⟩,rfl⟩
  have hm : A ∩ W ∈ R := hall (Finset.mem_image.mpr ⟨A,ha,rfl⟩)
  obtain ⟨B,hb,ab⟩ := Finset.mem_image.mp hm
  obtain ⟨hbo,hbe⟩ := Finset.mem_filter.mp hb
  have eq := trace_injection h hk hp hbo ha ab
  exact eq ▸ hbe

#print axioms outside_constant



/- This is explicitly conditional on the finite test. The companion
programs check that premise outside Lean, not in this file. -/
public theorem upper_of_finite_test
    (test : ∀ K L : Finset (Finset α), Passes K L 42 →
      L.card + (compatible K L).card ≤ 42)
    (h : Problem F) : F.card ≤ 42 := by
  by_cases hl : 42 ≤ F.card
  · obtain ⟨K,hk,hpass,_,_⟩ := reduction h hl
    exact (exact_if_tight h hk hpass.core.1 hl (test K _ hpass)).1.le
  · omega

#print axioms upper_of_finite_test

end Nano.Four
