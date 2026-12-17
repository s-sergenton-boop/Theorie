# Étude 151 — IX.E.6 : quotient polaire, complétion et coordonnées de Smith

## Quotient invariant
Pour A entière, s un vecteur, K(A)=Z^I/im(A). Le quotient par le sous-module engendré par [s] est isomorphe à Z^I/(im(A)+Zs), par le troisième théorème d'isomorphisme (API Submodule.quotientQuotientEquivQuotientSup, [Isomorphisms](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Isomorphisms.html)). Sur Z le sous-module engendré par un vecteur est le sous-groupe cyclique additif ; le cardinal du quotient est son index. Si pour tout z, Bz=Az+t(z)s, alors im(B)+Zs=im(A)+Zs, par les deux inclusions (soustraction ou addition du terme t(z)s). Cette preuve ne suppose ni non-singularité ni planéité. Dans un réseau ancré à b, ajouter l'arête de a à b ajoute au laplacien réduit le terme z(a)s (la valeur est l'extension par zéro au sol) ; la somme d'incidences se scinde suivant l'unique nouvelle colonne. L'équivalence du quotient est donc exacte, y compris si le réseau n'est pas connexe. Pour une présentation primitive connexe à b, l'index est m>0 et le nombre d'arbres complétés vaut m(w+h). L'ordre dans la complétion est w+h par cancellation de m. Ce n'est pas une équivalence du groupe critique entier, et la preuve ne traite pas la dualité des complétions.

## Coordonnées polaires dans les certificats de 150a
La classe d'un vecteur x est envoyée sur Lx modulo les facteurs d. Le réétiquetage transforme x en x∘e. Dans les six exemples, e place le sommet supérieur au dernier indice, donc x est le dernier vecteur de base. On lit la dernière colonne de L, réduite modulo la diagonale. Le transport des certificats sur une matrice égale est rendu explicite pour préserver les champs numériques définitionnellement (aucun changement de ces matrices ou des énoncés 150a).

| Pavage | Facteurs h | Coordonnées h | Facteurs v | Coordonnées v |
|---|---|---|---|---|
| 32×33 | 2,32 | 0,5 | 66 | 34 |
| 112×112 | 37632 | 33936 | 2,18816 | 1,4872 |
| 130×79 | 130 | 23 | 79 | 38 |

Seuls facteurs non triviaux ; les valeurs sont pour ces certificats particuliers et ne sont pas indépendantes du choix de Smith. Les coordonnées sont calculées exactement par réduction entière. Pas de théorème de normalisation générale. La séparation des modules permet de conserver les lourds certificats de 150a compilés.

## Retour 151 et correction 151a
Les neuf cibles de la branche Smith compilent sans avertissement, dont les trois modules de coordonnées polaires. Deux échecs indépendants : le_sup_left et le_sup_right doivent être typés comme inclusions de sous-modules avant leur application aux preuves d'appartenance ; dans PolarLaplacianUpdate, la branche négative de by_cases requiert Ne.symm explicite. Aucun changement mathématique. Reprendre ces deux modules et leurs deux descendants, puis contrôle consolidé. Quota communiqué 41 %.

## Livraison candidate
8 nouveaux modules et 31 nouveaux noms (dont un dans IntegerSmithCokernel). Les deux branches quotient/coordonnées sont indépendantes ; reconstruire les trois équivalences Smith mais pas les certificats numériques, puis contrôle consolidé unique. Version verrouillée inchangée. Pas de Lean local.

## Validation 151a
151a : compilation ciblée et globale (3105 jobs), audit des 2702 noms, aucun avertissement, anomalie ou divergence ; 248 modules, 4271 constantes distinctes, 4294 occurrences, 519 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-ki4v4mjg, sources a228a1d37b2e29e0ca2828f7322becf9803f9440a397de9f68baa0868477e8f0.
