# Bilan 195 — Mission023 — IX.L.1 et certificat I1

23 décembre 2026. Intégration et certification achevées ; P3 approuvée le 23 décembre 2026.

## 1. Périmètre scientifique

14/14 objectifs intégrés : A1–A6, B1–B7 et I1. Construction native du matroïde graphique, indépendance, bases, rangs, circuits, cocircuits, isomorphismes, dualité et mineurs. Composantes matroïdales, restrictions connexes maximales, décompositions directes, blocs graphiques, connexité et séparations. Certificat de non-unicité graphique par le chemin et l’étoile à quatre sommets.

## 2. Intégration et adaptations

Réutilisation des acquis historiques et des interfaces natives de Mathlib. Mutualisation du transport des circuits et généralisation du transport des suppressions, contractions et mineurs. Finitude formulée sur le support ou le rang lorsque possible. Identification des deux formulations de la 2-connexité graphique. Correspondances historiques F4–F6 établies sous leurs hypothèses respectives. Productions expérimentales préservées.

## 3. Architecture

Neuvième bibliothèque Matroides explicitement approuvée : GraphicMatroid, GraphicMatroidTransport, GraphicMatroidConnectivity, GraphicMatroidBlocks, MatroidTransport, MatroidComponents et MatroidSeparations. Certificat GraphicMatroidNonUniqueness dans Certification. Namespaces Matroid, Theorie.Matroides et Theorie.Reseaux selon la nature des résultats. Aucune migration historique. Adaptations certificatives et verrou technique autorisés, rétrocompatibilité vérifiée.

## 4. Couverture et limites scientifiques

Les 14 objectifs sont couverts. La correspondance entre connexité matroïdale et 2-connexité du support simple exige notamment absence de boucle, absence de sommet isolé et au moins trois sommets. Les cas dégénérés sont distingués. Le rang naturel est utilisé dans son domaine de rang fini. Le certificat I1 ne constitue pas le théorème général de Whitney. IX.L.2–4 et les autres certificats ne sont pas engagés.

## 5. Certification officielle

Contrôle 134b réussi le 23 décembre 2026 à 07:34:02 UTC. Lean 4.33.1 et Mathlib inchangés. 435 modules, 4036 jobs Lake, 4221 déclarations sélectionnées, 7655 constantes distinctes inspectées. Aucun avertissement, axiome non usuel, anomalie ou divergence.

Rapport : temp/controle134-sdpkloib/rapport.json.

SHA-256 : 83b8188e70804d048f207dd28b87745d4488befce872f5357824fab98119d731.

Agrégat des sources : cdbd46ba89e1a04b5b6dad94035f31e5e45fbe79acce61dd1bd8a2e1e7b3ceab.

Verrou technique : a52fdc1356b92e518354da75dac5feeb2ab9855850c0d2a774fe0b1b003af3c2.

## 6. Conservation patrimoniale

7412/7412 constantes historiques conservées sans modification ; 243 constantes supplémentaires. Sélection historique conservée : 4040/4040, augmentée de 181 déclarations. Aucune source Lean historique modifiée.

## 7. Signalements et réserves

28 signalements d’origine, dont deux nouveaux concernant indexedDegree.eq_1 et restrictedDegree.eq_1 : identité des types et des corps. 63 redondances d’importation, dont quatre nouvelles dans GraphicMatroid et GraphicMatroidConnectivity, conservées comme dépendances explicites. Aucun signalement bloquant. Les incidents opérationnels de lancement et de syntaxe des commandes officielles ont été corrigés sans modification des sources certifiées.

## 8. Proposition P3

P3 de Mission023 explicitement approuvée. Documentation active actualisée conformément à son organisation approuvée. Les actualisations documentaires postérieures au contrôle sont distinguées des sources certifiées. Référence scientifique publiée : lot 194. Publication du lot 195 explicitement autorisée ; concordance distante à vérifier. Aucune mission suivante engagée.
