# Étude 156 — IX.G.5 : structures certifiées des quotients polaires

## Preuve
Une application Z-linéaire surjective f:K→ZMod m (m>0) qui annule p annule Zp. Elle se factorise par K/Zp ; l'application induite demeure surjective. Si |K/Zp|=m, les deux ensembles sont finis et l'application est bijective, donc une équivalence Z-linéaire. Cette preuve ne suppose ni que K ni que son quotient soient cycliques a priori. Dans le produit de Smith, prendre une coordonnée i puis réduire modulo un diviseur m de d_i. La projection est surjective (placer une valeur sur cette seule coordonnée), et ZMod.castHom est surjectif. Composer avec l'équivalence Smith existante.

| Pavage | Coordonnée horizontale (indice Fin) | Facteur | Classe | Réduction m | Structure commune |
| --- | ---: | ---: | ---: | ---: | --- |
| 32×33 | 3 | 2 | 0 | 2 | ZMod 2 |
| 112×112 | 9 | 37632 | 33936 | 336 | ZMod 336 |
| 130×79 | 4 | 130 | 23 | 1 | ZMod 1 |

Les divisibilités et annulations sont calculées exactement. Les indices m sont certifiés en 149, les coordonnées en 151a, la dualité des complétions en VIII. Les équivalences de 155b transportent les structures horizontales aux réseaux verticaux sans recalcul des matrices. La classe polaire des complétions est envoyée sur son opposée dans les trois exemples ; l'équivalence complète est celle de 152d. Ne pas déduire une cyclicité universelle du quotient, un scindage général, ni une structure complète des groupes critiques complétés. La présente preuve calcule la structure du quotient et non les facteurs de Smith des complétions.

## API et livraison
Documentation Mathlib courante consultée au sujet de ZMod.castHom_surjective, Nat.bijective_iff_surjective_and_card, Nat.finite_of_card_ne_zero et Submodule.liftQ_apply : https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/ZMod/Basic.html ; https://leanprover-community.github.io/mathlib4_docs/Mathlib/SetTheory/Cardinal/Finite.html ; https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Quotient/Basic.html . Version verrouillée à valider par compilation. Réemploi de 149–155b, aucune nouvelle attribution scientifique externe. Quatre nouveaux modules, quinze noms ; un build générique, puis trois branches d'exemples, contrôle global unique après succès. Pas de modification des certificats numériques.

## Validation 156
156 : build global 3119 jobs, 262 modules, 2758 noms historiques, 4412 constantes distinctes, 4437 occurrences, 558 imports, 25 redondances, zéro avertissement, anomalie ou divergence, axiomes usuels. 16 origines multiples, 1 origine externe, 1 différence de corps (nombres inchangés). Rapport promu temp/controle134-tc56sng6, sources 6fca1e38b9a9b047853070aa512943cf2bd5a82164ca8db0f23bc83f14567e2d.
