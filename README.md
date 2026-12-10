# System Rωμ
Rωμ (Rome) is Rω with recursive types, terms, and row complements. 
Some of this work appears in CPP 2027 (see [Rome-CPP2027](https://github.com/IowaFP/Rome-CPP2027)).

This work is kept separate from [ROmega](https://github.com/IowaFP/ROmega)
because ROmega is *denotational*, which requires level indexing of kinds, types,
and terms. Although the two repositories have substantial overlap, the net
effect of level stratification is two similar but fundamentally incompatible
sets of ASTs. Likewise, by consequence of the expression problem, the ASTs for
Rome have type/term constructors that the ASTs for Rω must admit.  Each library
*could* make use of the same prelude, and some overlapping code. However it
remains a cleaner option to keep each separate.

## Artifact & Agda Code
See [./Rome/README.lagda.md](./Rome/README.lagda.md) for a summary of
the artifact and its claims.

## Background
You can learn more about:
- Rosi via our [github documentation](https://github.com/IowaFP/Rosi);
- The *Rose* family of type systems via our POPL'19 publication [Abstracting
  Extensible Data Types](https://dl.acm.org/doi/epdf/10.1145/3290325);
- System Rω, the predecessor of Rωμ, via our ICFP '23 publication [Generic
  Programming with Extensible Data Types](https://arxiv.org/abs/2307.08759); 
- Type computation and Normalization-by-Evaluation of Rωμ types in my CPP 2027 publication 
  [Normalization by Evaluation of Higher-Order rows](https://doi.org/10.1145/3871849.3871874); and
- System Rωμ more broadly via our unpublished manuscript [Abstracting Extensible Recursive
  Functions](https://arxiv.org/abs/2410.11742).


