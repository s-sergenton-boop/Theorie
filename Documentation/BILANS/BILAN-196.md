# Bilan 196 — Mission024 — IX.L.2 partielle et certificat I2

23 décembre 2026. Intégration et certification achevées ; P3 approuvée et publication autorisée le 23 décembre 2026.

## 1. Périmètre scientifique

9/9 objectifs intégrés : C1 suppression des sommets isolés ; C2 identification entre composantes distinctes ; C3 scission inverse ; C4 torsion de Whitney ; C5 conservation des circuits et du matroïde graphique ; C6 relation intrinsèque de 2-isomorphie et invariance matroïdale ; D1 caractérisation des cocircuits non séparants ; D2 reconstruction de l’incidence ; I2 certificat explicite de non-unicité graphique par torsion.

## 2. Traitement de P2 et adaptations patrimoniales

Expertise P2 consolidée favorable aux neuf objectifs, réserve initiale C6 levée. Classe A : résultats scientifiques conservés. Classe B : réutilisation des transports historiques de sommets, arêtes, orientations, cycles, circuits et matroïdes ; conservation des interfaces spécialisées justifiées. Le retournement signé utilise signedEdgeEquiv et son involutivité ; la négation des bilans utilise Matrix.mulVec_neg. Les transports génériques de connexité, cocircuits, suppression et équivalence inverse sont regroupés. Classe C : clôture équivalente native Relation.EqvGen déjà adoptée en P2 complémentaire ; redondance whitney_mapEquiv_dual éliminée par les interfaces natives de Mathlib. Classe D : auxiliaires répartis selon leurs dépendances et leur rôle dans les preuves. Classe E : aucune réserve résiduelle.

Les représentants finis de C6 préservent les transports entre univers et les correspondances explicites d’arêtes. Le certificat I2 est renforcé par une preuve de 2-isomorphie générale, dont découle son isomorphisme matroïdal. Productions expérimentales préservées.

## 3. Architecture

Neuf nouveaux modules : Graphes/WhitneyTransformations, WhitneyCircuits, WhitneyTwoIsomorphism et VertexDeletion ; Matroides/GraphicMatroidWhitney, NonseparatingCocircuits, GraphicMatroidNonseparating et GraphicMatroidReconstruction ; Certification/WhitneyNonUniqueness. Aucune modification Lean historique. Maintien du namespace scientifique Theorie.Reseaux pour les interfaces intégrées.

Les dépendances de WhitneyTwoIsomorphism vers Reseaux.DoubleRootedForestTransport et de VertexDeletion vers Matroides.GraphicMatroidConnectivity sont conservées pour réutiliser les résultats historiques. Les invariances dépendant de GraphicMatroidBlocks sont placées dans Matroides. Aucune migration ou refactorisation préventive.

## 4. Couverture et limites scientifiques

C1–C6, D1–D2 et I2 intégralement couverts. C6 établit le sens direct du théorème de Whitney, sans définition circulaire par l’isomorphisme matroïdal. D1 et D2 respectent les hypothèses de finitude, absence de boucle et 3-connexité pertinentes. La reconstruction porte sur les incidences non orientées. I2 distingue les supports simples par leurs degrés maximaux six et cinq. La réciproque générale, D3–D8, IX.L.3–4 et les autres certificats restent différés.

Couverture cumulée d’IX.L : 23/60 objectifs, dont 13/13 pour IX.L.1, 8/14 pour IX.L.2 et 2/5 certificats.

## 5. Certification officielle

Contrôle 134b réussi le 23 décembre 2026 à 17:50:28 UTC. Lean 4.33.1 et Mathlib inchangés. 444 modules, 4045 jobs Lake, 4409 déclarations sélectionnées, 7923 constantes distinctes inspectées. Autotests réussis. Aucun avertissement, axiome non usuel, anomalie ou divergence.

Rapport : temp/controle134-1cytst0v/rapport.json.

SHA-256 : 77db6bd333307aa77c23873afe25edb471a2c84927a4267752a9e2c41d6ad3ac.

Agrégat des sources : efbc8abc55ba4d6f40323fd1a7f694dc21ebb4f87148073bea141e8277947c64.

Verrou technique inchangé : a52fdc1356b92e518354da75dac5feeb2ab9855850c0d2a774fe0b1b003af3c2.

## 6. Conservation patrimoniale

Comparaison officielle avec le lot 195 : 7655/7655 constantes historiques conservées, 268 constantes supplémentaires, aucune disparition ni modification historique de module, signature, type, corps, nature ou axiomes. Sélection historique conservée : 4221/4221, augmentée de 188 déclarations. Intégrité du rapport et de ses pièces vérifiée ; aucun écart local avant les actualisations documentaires postérieures au contrôle.

## 7. Signalements et réserves

29 signalements d’origine, dont un nouveau : whitneyIdentify.congr_simp, types et corps identiques. 65 redondances d’importation, dont deux nouvelles : GraphicMatroidTransport dans GraphicMatroidWhitney et MatroidTransport dans NonseparatingCocircuits, conservées comme dépendances scientifiques explicites. Aucun signalement bloquant.

Les incidents intermédiaires de compilation et de syntaxe des commandes ont été résolus avant certification. Les outils officiels, le verrou technique et les dépendances partagées sont inchangés. Les actualisations documentaires postérieures au contrôle sont distinguées des sources certifiées.

## 8. Proposition P3

P3 explicitement approuvée pour les neuf objectifs et leur intégration patrimoniale. Référence publiée actuelle : lot 195, commit dfa3d66386a403823b7ac76ce735396ec41ae98e. Publication du lot 196 explicitement autorisée le 23 décembre 2026. Aucune mission suivante engagée.

Réserve stylistique non bloquante constatée avant publication : six espacements terminaux dans WhitneyTwoIsomorphism et GraphicMatroidWhitney, conservés pour maintenir strictement les empreintes des sources certifiées. Aucune incidence scientifique ni certificative.
