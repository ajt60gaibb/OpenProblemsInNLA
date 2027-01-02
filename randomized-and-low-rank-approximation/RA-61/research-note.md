# RA-61 — One connectivity bound for both edge signs

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

The [supporting argument from RA-60](#supporting-argument-from-ra-60) in the same submission is included below.

**Question.** For each $`d`$, is there a constant $`k_d`$ such that for every $`k_d`$-vertex-connected simple graph on $`n`$ vertices both edge-row matrices with blocks $`(p_v,\pm p_u)`$ in columns $`(u,v)`$ for each edge $`u< v`$ have rank at least $`dn-d^2`$ for generic $`p_u\in\mathbb R^d`$?

**Source.** Garamvölgyi et al. (2025), Conj. 8.1. [*Sufficient conditions for bipartite rigidity, symmetric completability and hyperconnectivity of graphs*](https://arxiv.org/abs/2511.00298).

## Proposed solution

**Proof.** For $`d=1`$ a spanning tree already gives $`n-1`$ independent rows by removing leaves. Suppose $`d\ge2`$, put $`h=2d^2`$ and fix $`\tau\in\{1,-1\}`$. For the equations

```math
 p_j^\top z_i+\tau p_i^\top z_j=0
```

choose generic inputs and a generic kernel vector as in RA-60. If the kernel dimension is $`m`$, the joint transcendence degree is $`dn+m`$. Again subtract $`d`$ per input when counting increments.

Put $`A^\#=-\tau A^\top`$. For an orbit $`H=\{A,A^\#\}`$ of this involution let $`V_H`$ consist of all $`i`$ such that $`z_i=Bp_i`$ for some $`B\in H`$. Keep the family $`\mathcal F`$ with $`|V_H|\ge h`$. It is finite since one of the two maps is determined by at least $`d`$ inputs. Fix one witnessing map per membership. If any set covers every vertex, one matrix suffices to determine all outputs from the inputs, up to finite choices. Thus $`m\le d^2`$. Suppose all sets are proper.

**Shared vertices.** Let $`t_i`$ count memberships. Independently choose one representative uniformly from each orbit, and let $`s_i`$ count how many of the fixed witnesses at $`i`$ were selected. For $`t_i\ge2`$ this count stochastically dominates $`\mathrm{Bin}(t_i,1/2)`$, allowing for singleton orbits.

First introduce inputs with $`s_i\ge2`$ and then the representatives. Considering a full $`d^2`$ variables for each, the agreement lemma of RA-60 gives at least $`d\sum_i(s_i-1)_+`$ independent constraints. Next introduce the remaining shared inputs. Each satisfies $`(B-C)p_i=0`$ for two distinct, now known, witnesses from different orbits, saving at least one dimension. All shared outputs are determined. The expected saving per shared vertex with $`t=t_i`$ is at least

```math
 \mathbb E\max(1,2(\mathrm{Bin}(t,1/2)-1))
 =t-2+(t+3)2^{-t}\ge t/2,
```

by direct evaluation at $`t=2,3`$ and $`t-2\ge t/2`$ thereafter. Fix a choice giving at least this total saving.

**Other vertices.** Take a uniform permutation of all vertices and skip shared vertices. A vertex with one membership contributes no positive excess. If it has a neighbor $`j`$ outside its set, the equation $`p_i^\top(z_j-B^\#p_j)=0`$ for its witness $`B`$ saves one dimension whenever $`j`$ is known, with probability at least $`1/2`$.

At a vertex with no memberships the neighbor columns $`(p_j,z_j)`$ have rank at least $`d+1`$. Otherwise $`z_j=Ap_j`$ on all neighbors and the equations force $`z_i=A^\#p_i`$, giving a kept orbit by minimum degree. Select $`h`$ neighbors retaining that rank lower bound. The number $`s`$ preceding $`i`$ is uniform on $`\{0,\ldots,h\}`$, and their set is uniform given $`s`$. Every $`d`$ columns are independent. As in RA-60, a further vector outside their span is sampled with probability at least $`(s-d)/(h-d)`$ when $`s\ge d`$. Thus the expected rank of constraints on $`(p_i,z_i)`$ is at least

```math
 \frac{1}{h+1}\sum_{s=0}^{h}\left(\min(s,d)+\frac{(s-d)_+}{h-d}\right)
 =d+\frac{h+1-d(d+2)}{2(h+1)}\ge d.
```

These vertices contribute nonpositive expected excess. Each proper set has at least $`h`$ internal boundary vertices by connectivity. Counting half a dimension per such membership gives $`m\le(d^2-h/2)|\mathcal F|=0`$ in this case. Together the two cases give $`m\le d^2`$. Both signs admit the same generic inputs.

## Supporting argument from RA-60

**An agreement lemma.** Suppose distinct linear maps $`B_j:\mathbb R^a\to\mathbb R^b`$ agree on shared vectors from a jointly generic family $`(p_i)_i`$ indexed by their sets $`I_j`$. If $`t_i`$ sets contain $`i`$, the agreements have rank $`b\sum_i(t_i-1)_+`$ as linear equations on the maps. Here $`x_+=\max(x,0)`$.

To prove this, let $`P=(p_i)_i`$, let $`U_j`$ be the coordinate space supported on $`I_j`$ and set $`L_j=U_j\cap\ker P`$. These spaces $`L_j`$ have direct sum. Otherwise, over the rational function field $`\mathbb Q(P)`$, take a shortest relation $`\sum_{j\in J}u_j=0`$ with $`0\ne u_j\in L_j`$. This is the only relation on these vectors up to scale, since a second could eliminate a term. Differentiate their rational coordinates in a direction $`D`$ to get

```math
 \dot u_j\in U_j,\quad P\dot u_j=-D u_j,\quad \sum_{j\in J}\dot u_j=0.
```

Given $`v_j\in U_j`$ with $`P\sum_{j\in J}v_j=0`$, we can prescribe $`-Du_j=Pv_j`$ simultaneously because the sole relation is respected. Then $`v_j-\dot u_j\in L_j`$, proving

```math
 \left(\sum_{j\in J}U_j\right)\cap\ker P=\sum_{j\in J}L_j.
```

The equality remains true over the reals. On the union of these supports, the assignment $`e_i\mapsto B_jp_i`$ is well defined and annihilates each $`L_j`$, hence factors through $`P`$. Every $`I_j`$ in the relation spans the input space since $`L_j\ne0`$. This forces all those $`B_j`$ to be equal, a contradiction. Finally, for each output coordinate compare each map at a shared index to one chosen reference map there. A dependence among these differences would give coefficient vectors $`u_j\in L_j`$ summing to zero. Directness forces them all to vanish, and the nonreference coefficients recover the entire dependence. This proves the lemma.
