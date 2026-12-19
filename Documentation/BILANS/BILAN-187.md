# Bilan 187 — Intégration et certification scientifique d’IX.J.2

19 décembre 2026 — Candidat local certifié techniquement, soumis à P3. Expérience C3, phase 5.

## Autorité et périmètre

Programme de 45 objectifs approuvé dans [l’étude 186](../ETUDES/ETUDE-186-IX-J-2.md). P1 et P2 acquis. Intégration des 21 missions du laboratoire, sans modification de leurs originaux. La mission scientifique et METHODOLOGIE demeurent inchangées. Aucun engagement d’IX.J.3 ni publication.

## Acquis scientifiques

- A : sommes pondérées sur les familles historiques, spécialisation unitaire, morphismes et indépendance de la racine.
- B : Cauchy–Binet pondéré et développement par déterminants de Gram.
- C : Kirchhoff pondéré, mineurs principaux, positivité et support strictement positif.
- D : polynômes multivariés des arbres et forêts, coefficients exacts, multiaffinité, degrés et invariances.
- E : polynôme des bases graphiques, rang, forêts maximales, Tutte et vrais mineurs.
- F : théorème pondéré des forêts matricielles, polynôme conjoint et coefficients selon le nombre de racines.
- G : rapports électriques pondérés, compatibilité unitaire et arbres contenant une arête.
- H : certificats exacts, série, parallèles, boucle, triangle, deux composantes et cas dégénérés.

Couverture : 45/45 objectifs. Correspondances détaillées dans le [registre exhaustif](../ETUDES/ETUDE-187-INTEGRATION.md).

## Intégration déclarative

170 déclarations expérimentales : A 129, B 7, C 4, D 30, E 0. Intégration de 166 déclarations explicites nouvelles, dont 12 définitions et 154 théorèmes. Quatre redondances traitées ; deux certificats anonymes G4 conservés. Les sept adaptations sont justifiées dans le registre exhaustif. Aucune exclusion scientifique.

## Architecture

27 modules nouveaux : Fondations 6, Graphes 3, Reseaux 14, Certification 4. Aucun module historique modifié. Les globs historiques de Lake suffisent ; aucun agrégateur ni changement technique nécessaire. Le module autonome initial de compatibilité G4, sans constante nommée, a été fusionné dans WeightedSeriesMixed pour respecter les exigences de l’inventaire officiel.

## Certification et comparaison historique

| Indicateur | Lot 185 | Candidat 187 |
| --- | ---: | ---: |
| Modules | 328 | 355 |
| Tâches Lake | 3190 | 3217 |
| Déclarations auditées | 3377 | 3543 |
| Constantes distinctes | 5338 | 5555 |
| Occurrences | 5364 | 5582 |
| Redondances d’imports | 34 | 37 |
| Origines multiples | 17 | 18 |
| Origines externes | 1 | 1 |
| Différences de corps signalées | 1 | 1 |
| Avertissements à examiner | 0 | 0 |
| Anomalies | 0 | 0 |
| Divergences | 0 | 0 |

Compilation globale réussie. Audit officiel : axiomes usuels uniquement (propext, Classical.choice, Quot.sound). Contrôle consolidé CONTROLE_134b=OK. Comparaison nominative : aucune constante historique supprimée, aucune modification détectée de signature, type, corps, nature ou dépendance axiomatique. Trois changements d’attribution de module concernent current.eq_1, divergence.eq_1 et reducedIncidence.eq_1.

Rapport local : temp/controle134-xw1xd04q/rapport.json.
SHA-256 : b345bf76ec17738ad9ae65c72e9658fefcb3059f3d9ad61077a2631f517094a9.
Empreinte officielle des sources : 79ec4a4cf3fe5da2730fdd5342cabc09c4983af5748727ddbcba5ea5d4a0dd82.

Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 ; mathlib 0df444a360eaa60ab8c11dca51a86af692955474 ; Lake 5.0.0-src+819816b. Outillage, configuration technique et neuf dépendances externes inchangés.

## Couverture axiomatique et provenance

3543 constantes directement auditées, 1375 couvertes transitivement, 637 non retrouvées dans cette sélection historique. Cette dernière catégorie ne constitue pas une anomalie axiomatique. Les 166 nouvelles déclarations explicites sont directement auditées. Les 51 autres constantes supplémentaires constituent un accroissement net, distinct du périmètre expérimental P2.

Nouvelle origine multiple : weightedRootedForestSum.congr_simp, types et corps identiques. Trois redondances d’imports supplémentaires conservées pour expliciter les dépendances scientifiques : WeightedCompatibility dans WeightedSeriesMixed, WeightedForestPositivity dans WeightedZeroBridge et EffectiveDeterminants dans WeightedEffectiveDeterminants.

## Invariants et limites

Familles historiques, indices parallèles, boucles, vrais mineurs, généralité algébrique et conventions électriques conservés. Les forêts maximales ne sont pas assimilées aux arbres en situation non connexe. Les coefficients sont exacts ; les choix de racines sont distincts. H4 exige exactement une racine par composante. H5 ne revendique aucune résistance physique pour les conductances nulles. Les rapports électriques conservent leurs hypothèses globales d’accessibilité et de connexité.

Les mineurs non principaux généraux restent différés. Aucun nouveau numéro T, aucune revendication de nouveauté mathématique ou de nouvelle lecture bibliographique intégrale.

## Réserves et clôture

La différence ancienne entre empreintes globales de périmètres distincts demeure consignée ; elle ne constitue pas une preuve d’altération. La comparaison nominative officielle confirme la préservation des constantes historiques dans son périmètre. Elle ne vaut pas nouvelle expertise rétrospective exhaustive de toute la bibliothèque.

Sept incidents techniques résolus au cours de l’intégration ; aucun incident ouvert à ce stade. Le rapport final de phase 5 détaillera les corrections et le coût opérationnel C3.

Référence publique maintenue au lot 185, commit b7b3a68afd4c008b371e2a5bcaf458c1f3346b2f. Les pièces publiques d’audit 185 sont conservées jusqu’à la phase 6. P3 reste soumise à l’approbation de l’utilisateur. Aucune publication autorisée par le présent bilan.

## Addendum — Approbation P3 et préparation de la publication

Le 19 décembre 2026, l’utilisateur a explicitement approuvé P3 et clos la phase 5. Les 45 objectifs et les 170 correspondances expérimentales sont validés dans leur périmètre ; les 166 déclarations explicites et les 27 modules nouveaux sont certifiés. Les réserves historiques et les limites de couverture demeurent. La phase 6 prépare la publication du lot 187, incluant le lot documentaire 186, sans modification scientifique, méthodologique ou technique et sans nouvelle certification. Les huit pièces publiques d’audit proviennent du contrôle consolidé original. Le push est soumis à autorisation explicite préalable. IX.J.3 reste non engagée.
