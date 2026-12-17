# Étude 150 — IX.E.5 : certificats de Smith et groupes critiques

## Références et preuve
Stanley, *Smith normal form in combinatorics* (cf. ETUDE-146, §2–3), relie forme normale entière et groupe critique. Ici, on n'utilise ni une procédure de calcul non vérifiée dans une preuve, ni le théorème général d'existence ou d'unicité de Smith : les identités entières d'un certificat sont vérifiées par Lean. Pour A carrée et d naturel, soient L,R inversibles dans les matrices entières et L A R=diag(d). L'application x ↦ ((Lx)_i mod d_i)_i est surjective, puisque L est inversible et les réductions entières sont surjectives, y compris d_i=0. Son noyau est im(A) : Lx appartient à im(diag(d)) ssi il est divisible coordonnée par coordonnée par d_i ; grâce aux inverses de L,R, cette condition équivaut à x=A z pour un vecteur entier. Le premier théorème d'isomorphisme pour les modules donné par LinearMap.quotKerEquivOfSurjective établit une équivalence Z-linéaire. Le réétiquetage des indices préserve cette présentation. API consultée : [Isomorphisms](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Isomorphisms.html), [Quotient.Basic](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Quotient/Basic.html), [ZMod.Basic](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/ZMod/Basic.html), [Matrix.Mul](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Matrix/Mul.html). Documentation courante, version verrouillée à l'épreuve du build.

## Données exactes préparées
Les matrices sont extraites des laplaciens littéraux des lots VIII en supprimant la ligne et colonne zéro. Calcul préparatoire par opérations élémentaires entières sur lignes et colonnes (échanges, additions de multiples, changement de signe), suivi dans Python/Sympy 1.14 de la vérification des inverses et de la diagonale, comparée au calcul de Smith de Sympy. Aucune dépendance Python externe introduite dans Theorie : seuls les quatre matrices entières du certificat, les facteurs et les preuves Lean sont livrés. Les chaînes de divisibilité sont vérifiées séparément. Chaque identité matricielle est vérifiée entrée par entrée.

| Pavage | Facteurs non triviaux horizontaux | Facteurs non triviaux verticaux |
|---|---|---|
| 32×33 | 2, 32 | 66 |
| 112×112 | 37632 | 2, 18816 |
| 130×79 | 130 | 79 |

Les facteurs 1 correspondent à ZMod 1 trivial. Les cardinaux sont conformes aux six comptages d'arbres validés. La structure proposée distingue notamment les orientations du carré malgré l'égalité des cardinaux. Les équivalences portent sur le réseau original ancré, et non la complétion. Les preuves de cyclicité/non-cyclicité comme prédicats séparés, de la position de la classe polaire dans ces coordonnées, des invariants de la complétion et de l'indépendance de l'ancrage restent à traiter. Pas de théorème général d'existence ni d'unicité de Smith.

## Retour 150 et correction 150a
IntegerSmithCertificate, IntegerSmithCokernel et les trois modules de certificats numériques compilent sans avertissement (carré 69 s). IntegerCokernelReindex ne laisse qu'une égalité définitionnelle de fonctions, entre lambda et composition, après rw [h] ; ajouter rfl. Préparer également la jonction par une étape rfl explicite pour la composition de sous-matrices. Aucun changement de données, définition ni énoncé. Reprendre uniquement le réétiquetage et les quatre descendants différés. Quota communiqué 48 %.

## Livraison candidate
10 modules et 33 noms historiques ; 240 modules, 2671 noms. Les certificats numériques ne dépendent pas de la preuve d'équivalence du quotient : branches indépendantes. Les trois modules de jonction sont différés si leur dépendance échoue. Contrôle consolidé unique après succès. Pas de compilateur Lean local ; calcul préparatoire entier et syntaxe Bash vérifiés.

## Validation 150a
150a : compilation ciblée et globale (3097 jobs), audit des 2671 noms, aucun avertissement, anomalie ou divergence ; 240 modules, 4224 constantes distinctes, 4247 occurrences, 501 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-lc1lbnzb, sources 716e547327ac09d6d797e0c67b34d7464c57cd7d78fab7492371b89a61169a97.
