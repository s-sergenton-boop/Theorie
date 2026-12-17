# Étude 148 — IX.E.3 : groupe critique et classe polaire

## Question
Interpréter le multiplicateur m des dimensions primitives comme un invariant de groupe, en exploitant l'équivalence entière démontrée en 147b. Le facteur k des comptages n'est pas nécessairement cet index : k=m PGCD(w,h).

## Lecture et conventions
Voir les références déjà étudiées dans ETUDE-146 et ETUDE-147 (notamment Stanley sur Smith). API Mathlib consultée : [CardQuotient](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/FreeModule/Finite/CardQuotient.html), Submodule.natAbs_det_equiv ; [Index](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Index.html), card_mul_index. Documentation en ligne non assimilée à la révision verrouillée : élaboration locale à vérifier. Le quotient est celui du réseau original, non de sa complétion. Le choix du sol est explicite.

## Démonstration
Pour une matrice carrée entière A, définir K(A)=Z^I/im(A). Pour la classe [x], D[x]=0 ssi Dx appartient à im(A). Si les multiples nuls sont exactement les multiples de w, l'ordre additif est w par divisibilité mutuelle. Pour A de déterminant non nul, l'adjugée prouve son injectivité ; A induit un isomorphisme du réseau entier sur son image. Le théorème de Mathlib sur le cardinal du quotient par un sous-module muni d'une telle équivalence donne |K(A)|=|det A|. Appliquer au laplacien réduit L_b ; la connexité au sol assure le déterminant non nul, le théorème arbre-matrice déjà formalisé donne |K|=τ. La classe polaire est la classe du vecteur source e_a, et son ordre est le dénominateur commun exact de la solution de courant unitaire dans le cadre 147. Pour un pavage primitif et un réseau compatible, 147b identifie alors cet ordre à w. Dans le réseau de niveaux, τ=mw, donc l'index du sous-groupe engendré par la classe polaire est m, puisque w>0. Ainsi k est cet index multiplié par PGCD(w,h). Dans l'orientation transposée, le théorème général s'applique à la largeur du pavage transposé.

## Portée et limites
Pas d'hypothèse de perfection, simplicité, planarité ou absence d'arêtes parallèles pour les théorèmes considérés. Aucun choix d'isomorphisme canonique entre ancrages, aucune décomposition directe du groupe, aucun résultat Smith anticipé. Une même cardinalité ne détermine pas un groupe. Les exemples numériques et l'extension explicite à d'autres présentations de réseaux seront groupés avec la suite, après validation.

## Retour 148 et correction 148a
Le conoyau générique, la classe polaire et son ordre pour un pavage primitif compilent. Un avertissement concerne exclusivement un argument simp inutile. La preuve du cardinal échoue sur une différence de présentation du morphisme additif sous-jacent (coercition de l'équivalence ou projection toAddMonoidHom) : typer explicitement le résultat de Submodule.natAbs_det_equiv avec le même morphisme que dans he, par égalité définitionnelle. Aucun énoncé modifié. Les deux descendants de IntegerMatrixCokernelCard étaient différés ; relancer les six cibles (Lake incrémental), puis contrôle consolidé unique. Quota communiqué 60 %.

## Retour 148a et correction 148b
La branche de l'ordre compile sans avertissement ; l'égalité de morphismes et l'application de natAbs_det_equiv sont acceptées. Seul nom du lemme déterminant inconnu. La documentation de Mathlib.LinearAlgebra.Determinant indique Matrix.det_mulVecLin comme nouveau nom de LinearMap.det_toLin' (dépréciation datée 2026-11-25). Employer l'identité explicitement typée et résoudre par le nom disponible, sans modification de la version verrouillée. Reprendre uniquement la branche cardinalité et la jonction, puis contrôle global.

## Livraison candidate
6 modules, 24 noms sélectionnés ; 225 modules, 2609 noms. Deux branches après le conoyau générique : ordre sans cardinalité, cardinalité par le déterminant ; jonction pour l'index dans le réseau de niveaux. Contrôle consolidé unique après succès. Pas de compilation Lean locale ; vérifier les signatures de Mathlib à la révision verrouillée par les builds ciblés.

## Validation 148b
148b : compilation ciblée et globale (3082 jobs), audit des 2609 noms, aucun avertissement, anomalie ou divergence ; 225 modules, 4075 constantes distinctes, 4096 occurrences, 466 imports, 25 redondances, 14 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-4o_976nj, sources 08b1514e9461dd769f25db650a22f1f07026f91e6f321f080be6dafbd49f1879.
