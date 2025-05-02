# Formalisation of the Bruhat-Tits Tree

This repository contains a formalisation of the **Bruhat-Tits tree** of the general
linear group $$\mathrm{GL}_2$$ over a discretely valued field $$K$$ and a proof that it is a regular tree
of degree $$q + 1$$ where $$q$$ is the cardinality of the finite residue field.

## Layout of the repository

The code is organized into the five folders `Cartan`, `Graph`, `Harmonic`, `Lattice` and `Utils`.

The folder `Graph`contains the main constructions:
- The vertices of the Bruhat-Tits tree are defined in the file [`Graph/Vertices.lean`](BruhatTits/Graph/Vertices.lean),
and the edges in [`Graph/Edges.lean`](BruhatTits/Graph/Edges.lean).
- The Bruhat-Tits tree is defined as a graph `BTgraph` in [`Graph/Graph.lean`](BruhatTits/Graph/Graph.lean).
- The main theorem `theorem BTtree` which shows that the Bruhat-Tits graph is indeed a tree can be found at the end of the file [`Graph/Tree.lean`](BruhatTits/Graph/Tree.lean).
- The file [`Graph/Regular.lean`](BruhatTits/Graph/Regular.lean) contains the theorem `btgraph_regular`, showing
that the tree is regular.
- In [`Graph/GroupAction.lean`](BruhatTits/Graph/GroupAction.lean) the action of
$$\mathrm{GL}_2(K)$$ on the tree is defined.

Vertices of the Bruhat-Tits tree are defined as homothety classes of $$R$$-lattices in $$K^2$$, where $$R$$ is a
DVR with fraction field $$K$$. The folder `Lattice` contains the formalisation of the notion of lattices as well
as various constructions needed to define the tree. Notably, the file
[`Lattice/Distance.lean`](BruhatTits/Lattice/Distance.lean) contains the
definition `dist` of the distance of lattices and various results about it.

An important result needed for the concept of distance of lattices and to define the edges of the tree is the **Cartan decomposition**. This result for the group $$\mathrm{GL}_n(K)$$ is formalised in the folder `Cartan` with the file
[`Cartan/Existence.lean`](BruhatTits/Cartan/Existence.lean) containing the decomposition result on the matrices and
[`Cartan/Uniqueness.lean`](BruhatTits/Cartan/Uniqueness.lean) containing the result
`theorem cartan_decomposition_unique`, that the diagonal matrix occurring in the decomposition is unique.

As an application, in the folder `Harmonic`, we verify a result in the context of harmonic cochains on the
Bruhat--Tits tree. The main result there, in [`Harmonic/Application.lean`](BruhatTits/Harmonic/Application.lean),
is `theorem BTlaplace_surjective`,
which shows surjectivity of a Laplacian. In [`Harmonic/Basic.lean`](BruhatTits/Harmonic/Basic.lean) we develop this
in a more general setup; we define a Laplacian for simple graphs and show surjectivity for certain trees.

The folder `Utils` contains auxiliary results, e.g., from linear algebra, that are needed in the main files, but are not directly related to the concepts we formalise.

For a visualisation of the dependencies, have a look at [the import graph](import_graph.pdf).

## Paper

For a short exposition of this formalisation, we refer to this [article](https://github.com/chrisflav/bruhat-tits/).
