import Mathlib

open SimpleGraph

structure CubicMultigraph (n : ℕ) where
  edgeCount : ℕ
  endpoints : Fin edgeCount → Sym2 (Fin n)

def mgLoopless {n : ℕ} (G : CubicMultigraph n) : Prop :=
  ∀ e, ¬ (G.endpoints e).IsDiag

def mgDegree {n : ℕ} (G : CubicMultigraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun e => v ∈ G.endpoints e)).card

def mgCubic {n : ℕ} (G : CubicMultigraph n) : Prop :=
  ∀ v, mgDegree G v = 3

def mgRetainedGraph {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (G.endpoints '' {e | e ∉ deleted})

def mgEdgeConnected {n : ℕ} (G : CubicMultigraph n) (k : ℕ) : Prop :=
  ∀ deleted : Finset (Fin G.edgeCount), deleted.card < k →
    (mgRetainedGraph G deleted).Connected

def mgSimple {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) : Prop :=
  (∀ e ∉ deleted, ¬ (G.endpoints e).IsDiag) ∧
    Set.InjOn G.endpoints {e | e ∉ deleted}

def mgMatching {n : ℕ} (G : CubicMultigraph n)
    (M : Finset (Fin G.edgeCount)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ G.endpoints e → v ∈ G.endpoints f → e = f

def mgAdmissible {n : ℕ} (G : CubicMultigraph n)
    (P M : Finset (Fin G.edgeCount)) : Prop :=
  mgMatching G M ∧ Disjoint P M ∧ (mgRetainedGraph G M).Connected ∧
    ∀ e ∉ M, (mgRetainedGraph G (insert e M)).Connected

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : CubicMultigraph n),
    mgLoopless G → mgCubic G → mgEdgeConnected G 2 →
    ∀ P : Finset (Fin G.edgeCount), P.Nonempty → mgSimple G P →
      ∃ M : Finset (Fin G.edgeCount), mgAdmissible G P M ∧
        (n + 6 - 2 * P.card) / 3 ≤ M.card
