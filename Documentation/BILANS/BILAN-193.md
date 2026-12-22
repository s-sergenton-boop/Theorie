# Bilan 193 — Mission021 — IX.K.3

22 décembre 2026. Intégration et certification achevées ; approbation humaine P3 acquise le 22 décembre 2026.

## 1. Couverture scientifique

| Objectif | Résultat intégré et certifié |
|---|---|
| G1 | Réseau dual intrinsèque dans l’espace réel engendré. |
| G2 | Inclusion du réseau entier dans son dual. |
| G3 | Base duale et coordonnées de Gram. |
| G4 | Bidualité et représentation rationnelle. |
| G5 | Groupe discriminant et identification au conoyau de Gram. |
| G6 | Finitude et cardinal donné par le déterminant de Gram. |
| H1 | Accouplement rationnel modulo les entiers. |
| H2 | Descente de l’accouplement au quotient. |
| H3 | Symétrie, bilinéarité et non-dégénérescence. |
| H4 | Expression par l’inverse de Gram ; indépendance du choix de base. |
| H5 | Surjectivité effective des projections des vecteurs entiers sur les réseaux duaux. |
| H6 | Identification canonique des discriminants par les projections et leurs noyaux. |
| I1 | Quotient commun des arêtes par la somme des réseaux entiers de cycles et de coupures. |
| I2 | Compatibilité avec les groupes critiques ancrés et le changement de sommet de référence. |
| I3 | Opposition des accouplements discriminants des cycles et des coupures. |
| I4 | Transport isométrique sous dualité d’incidence avec échange des cycles et coupures. |
| I5 | Compatibilité des classes d’arêtes marquées et des identifications critiques. |
| M6 | Triangle historique : deux discriminants de cardinal trois, classes correspondantes d’ordre trois, valeurs des auto-accouplements 1/3 et 2/3 modulo les entiers. |

Bilan : 18/18 objectifs couverts, soit G1–G6, H1–H6, I1–I5 et M6.

## 2. Arbitrages scientifiques

- H5 : la surjectivité est effective, par construction d’antécédents entiers utilisant les blocs identité des bases fondamentales ; une simple inclusion dans le dual ne suffirait pas.
- H6 et I1 : égalité des noyaux dans les deux sens ; les identifications reposent sur le quotient commun et non sur la seule égalité des cardinaux.
- I3 et I4 : distinguer l’anti-isométrie interne entre cycles et coupures et les isométries obtenues par transport sous dualité d’incidence.
- I5 : conserver les classes historiques marquées et les compatibilités de changement de référence.
- M6 : certificat obtenu par spécialisation des constructions générales, sans redéfinition du triangle historique.
- Rang nul : couvert structurellement par les constructions générales ; déterminant vide égal à un, discriminant trivial.

## 3. Patrimoine et architecture

Le [registre exhaustif 193](../ETUDES/ETUDE-193-INTEGRATION.md) consigne les 165 correspondances P2–P3, les sept noms supplémentaires, les substitutions et les empreintes des six sources.

156 noms communs, neuf substitutions ou mutualisations, sept noms supplémentaires : 163 déclarations intégrées, dont 153 publiques et dix privées. Aucun fichier Lean historique modifié.

Les constructions intrinsèques élémentaires relèvent de Fondations ; les constructions dépendant du Gram historique restent dans Graphes ; les compatibilités critiques relèvent de Reseaux/GroupesCritiques ; le triangle relève de Certification. Aucun changement de configuration Lake.

## 4. Décisions techniques d’intégration

- D01–D02 : préserver les déclarations historiques de Gram et réutiliser les réalisations intrinsèques.
- D03–D05 : réutiliser orthogonalité, complémentarité, quotient critique et triangle historiques.
- D06–D07 : conserver la configuration Lake et exclure les imports et noms expérimentaux de mission.
- D08–D09 : conserver l’implantation historique de Gram et exploiter la positivité de son déterminant.
- D10–D11 : généraliser la complémentarité sans connexité et employer les résultats Mathlib de projection.
- D12 : conserver le triangle historique et ses certificats métriques.
- D13 : qualifier le changement d’origine de Rat.castHom.congr_simp, sans changement de type, corps, signature, nature ou axiomes.
- D14 : conserver les deux imports directs redondants pour expliciter les dépendances scientifiques : Fondations.IntegerMatrixCokernelCard et Reseaux.GroupesCritiques.CriticalEdgeClasses.

Les adaptations comprennent également la mutualisation du transport rationnel-réel, la composition avec dualSubmoduleToDual, la simplification de son injectivité, l’interface publique intrinsèque de l’accouplement, la suppression des alias de quotient et la privatisation de dix auxiliaires.

## 5. Certification officielle 134b

| Indicateur | Résultat |
|---|---:|
| Modules | 420 |
| Jobs Lake | 3896 |
| Sélection historique | 4038 |
| Constantes distinctes inspectées | 7190 |
| Déclarations intégrées couvertes | 163/163 |
| Avertissements | 0 |
| Anomalies | 0 |
| Divergences | 0 |
| Axiomes non usuels | 0 |
| Signalements d’origine qualifiés | 24 |
| Redondances d’importation qualifiées | 59 |

Lean 4.33.1 ; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Contrôle consolidé réussi, code retour 0, le 22 décembre 2026 à 17:51:05 UTC. La sélection historique ne constitue pas l’inventaire exhaustif : les 163 nouvelles déclarations ont été rapprochées nominativement de l’inspection consolidée, avec vérification de leurs axiomes.

## 6. Conservation historique

Comparaison officielle avec le lot 192 : 6938/6938 constantes préservées, 252 constantes nouvelles distinctes, aucune disparition ni modification de signature, type, corps normalisé, nature ou axiomes. Une variation d’attribution d’origine qualifiée en D13. IX.K.1 et IX.K.2 préservées.

## 7. Justificatifs

- Rapport officiel : temp/controle134-i79o4u5z/rapport.json.
- SHA-256 : eaa60f2aa3efe31d695de0ddc78c1827f88aba180df0d165cc19631a438215af.
- Agrégat des sources : 6c3c465bcc3bae91eaca46ee1f90aafce64b73959c654025f7da2f32ee6929b6.
- Référence comparative : temp/controle134-cln7017w/rapport.json.
- SHA-256 de la référence comparative : 2a0a366d45b8e207536ff422543ef809bf72b48c830e8275960fce63c3bafb96.
- Vérification officielle des empreintes réussie, sans recompilation.
- Journaux locaux : /tmp/theorie-021-P3-certification-S9CR2V.log et /tmp/theorie-021-P3-patrimoine-JtKOiR.log.

## 8. Limites et proposition P3

Les résultats concernent le périmètre entier euclidien unitaire approuvé, avec les hypothèses graphiques exactes des sources. Les extensions pondérées générales, le Jacobien et l’accouplement de monodromie de IX.K.4 ainsi que IX.L ne sont pas engagés.

Aucune insuffisance scientifique résiduelle identifiée dans les 18 objectifs. P3 explicitement approuvée par l’utilisateur le 22 décembre 2026, après vérification terminale. Publication explicitement autorisée par une décision distincte dans le même message. Périmètre de 21 fichiers vérifié. Rapport officiel conservé sans modification. La publication effective est établie par concordance du commit avec origin/main.
