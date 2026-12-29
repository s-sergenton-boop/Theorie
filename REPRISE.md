# Reprise — Théorie

## Situation scientifique et opérationnelle

Missions 030–032 : X.A.1–X.A.3 intégrées et certifiées, 30/30 objectifs, 1541/1541 correspondances (A879 B612 C45 D5 E0). P3 approuvée le 29 décembre 2026. X.A.4 non engagée ; réexamen scientifique et approbation préalables obligatoires. Publication encore soumise à autorisation.

Mission029 : H1–H7 et I5 intégrés et certifiés, 208/208 correspondances. Théorèmes de Torelli et transports métriques. P3 approuvée ; lot 201 publié.

Mission028 : G1–G7 et I4 intégrés et certifiés, 211/211 correspondances. Réduction C1 et transports métriques pondérés. Lot 200 publié.

Mission027 : F3–F7 intégrés et certifiés, 240/240 correspondances. Géométrie de Delaunay et reconstruction. Lot 199 publié.

Mission026 — E1–E7, F1–F2 et I3 : dix objectifs intégrés, certifiés et publiés au lot 198. Quatre nouveaux modules et deux modules historiques enrichis ; 194/194 correspondances nominatives. Trois duplications internes supprimées. Classification individuelle P2 détaillée indisponible.

Mission025 — D3–D8 : six objectifs intégrés, certifiés et publiés au lot 197. Théorème général de Whitney et spécialisation unilatérale ; couverture expérimentale 422/422. Mission024 — C1–C6, D1–D2 et I2 : neuf objectifs intégrés et certifiés au lot 196.

Mission023 — IX.L.1 et I1 : 14/14 objectifs intégrés, certifiés et publiés. Architecture Matroides approuvée et réalisée. Construction native, transports, composantes, blocs, connexité et séparations. Certificat I1 de non-unicité graphique.

Référence Git de départ de Mission029 : lot 200 publié, commit a8caa06bffc44d0f787afa16ba30a4bc07ce91ae. Concordance locale avec origin/main constatée au démarrage.

IX.K.4 : Jacobien intrinsèque, monodromie parfaite sous connexité, inverses réduit et généralisés rationnels, compatibilité avec les discriminants des coupures et des cycles, transferts, ordres et indices polaires, dualité d’incidence. Triangle M7 : cardinal et ordre trois, monodromie 2/3 modulo ℤ. Convention μ = b_N = −b_Λ. Les acquis discriminants de IX.K.3 sont maintenus.

IX.K.1–3 : patrimoine à conserver intégralement. Arbitrages antérieurs à conserver : E6 distingue minimum des coupures non vides et connectivité par arêtes ; F1 distingue réseau nul et facteurs indécomposables non nuls ; F6 traite les partitions séparatrices de circuits, identification matroïdale réalisée par Mission023 ; E3 concerne la parité des degrés indexés, non un parcours eulérien global ; B27 traite explicitement les ponts.

IX.K : 77/77 objectifs intégrés, certifiés et publiés ; orientation clôturée. IX.L : [étude 195](Documentation/ETUDES/ETUDE-195-IX-L.md), 60 objectifs approuvés. Couverture locale intégrée : 60/60, dont 13/13 IX.L.1, 14/14 IX.L.2, 14/14 IX.L.3, 14/14 IX.L.4 et 5/5 certificats. IX.L intégralement certifiée ; P3 approuvée le 27 décembre 2026. T15, T16 et T17 demeurent des objectifs à long terme ; T16 ne se réduit pas à une énumération algorithmique. T17 concerne les pavages parfaits simples primitifs sous contraintes, dont la complétion de pavages partiels (voir THEOREMES §10). [Programme X](Documentation/PROGRAMME-X.md) approuvé (20 orientations, 80 étapes). [Étude X.A, lot 203](Documentation/ETUDES/ETUDE-203-X-A.md) approuvée : 40 objectifs attendus, A1–D10. Préserver RotationMap ; réexamen et approbation des choix substantiels avant formalisation de X.A.4. Missions 030–032 achevées ; X.A.4 non engagée.

Sources de suivi : [bilan 196](Documentation/BILANS/BILAN-196.md), [bilan 195](Documentation/BILANS/BILAN-195.md), [bilan 194](Documentation/BILANS/BILAN-194.md), [registre 194](Documentation/ETUDES/ETUDE-194-INTEGRATION.md).

## Référence certificative

Référence certificative locale du 29 décembre 2026 : contrôle 134b favorable, 511 modules, 8849 jobs Lake, 4830 déclarations de la sélection historique et 12025 constantes distinctes inspectées. Aucun avertissement à examiner, axiome non usuel, anomalie ou divergence. Audits complémentaires P3 : couverture nominale exhaustive des 1541 correspondances.

Rapport local de référence : `temp/controle134-p2c9nzfc/rapport.json`.

SHA-256 : `4d2e460f15bf9d8f4372ee0192f1bcabdfc7fe5547b0a33253ec23b20756ba5a`.


Comparaison avec le lot 201 : 9782 constantes historiques conservées, 2243 ajouts, aucune suppression ni modification détectée de signature, type, corps, nature ou axiomes. Seize transferts vers Fondations.PermutationOrbits et une variation technique de provenance.

Le pointeur `temp/dernier-controle.json` identifie le rapport officiel. L’empreinte du rapport a été vérifiée. L’outil officiel `Outils/theorie.py` propose les fonctions controle, etat, chercher, imports et diff. La fonction etat contrôle les empreintes sans relancer Lean.

Les écarts documentaires postérieurs à une certification doivent être distingués des écarts de sources scientifiques. Ne pas renouveler la certification sans motif probatoire.

## Mission, autorité et méthode

Formaliser en Lean/Mathlib les théories pertinentes pour les rectangles pavables par des carrés deux à deux différents ; développer une bibliothèque générale et réutilisable.

La mission originale et les règles applicables figurent dans [METHODOLOGIE.md](METHODOLOGIE.md). Les décisions humaines et leur statut figurent dans [DECISIONS.md](Documentation/DECISIONS.md). Les choix scientifiques substantiels et changements d’orientation requièrent l’accord de l’utilisateur. L’assistant conserve son devoir de critique et son autonomie technique ordinaire dans le cadre approuvé.

Distinguer les validations conceptuelle, mathématique et formelle. Consulter la littérature et Mathlib avant formalisation ; établir les hypothèses, les cas limites et les preuves mathématiques. Les sources Lean font autorité pour les énoncés exacts et les preuves. Consulter les documents de manière ciblée, sans reproduire les études, bilans et inventaires techniques.

## Environnement et contraintes opérationnelles

- WSL/Ubuntu, `~/Theorie`. Laboratoire distinct : `~/TheorieLaboratoire`. L’utilisateur seul exécute les commandes locales. Documentation française, identifiants Lean anglais.
- Mode Instantané exclusivement. Commandes locales sous Bash ; aucun nouveau script Python pour les missions en cours, invocation du dispositif officiel existant par python3 autorisée. Ni Codex, ni Work, ni LeanStream, ni LeanBridge.
- Commandes numérotées sur une seule ligne, retour par `2>&1 | iconv -f UTF-8 -t UTF-16LE | clip.exe`. Vérifier les statuts réels ; interrompre les opérations dépendantes en cas d’échec ; utiliser grep et find plutôt que rg.
- Lean 4.37.1 ; Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Aucun changement de version ni lake update sans accord. Préserver les dépendances partagées et le cache persistant `.lake/build`.
- Architecture : Fondations, Cartes, Graphes, Matroides, Reseaux, Pavages, Interfaces, Constructions, Exemples, Certification. Correspondances historiques dans `Outils/Architecture161.json`. Ne pas relancer Migration161.py.
- `Verifier.sh` : compilation incrémentale par défaut ; --audit compilation et audit ; --check contrôle sans compilation ; --full reconstruction du cache local ; --clean suppression du cache local uniquement. Axiomes autorisés : propext, Classical.choice, Quot.sound.
- Regrouper les opérations compatibles ; compilation séquentielle lorsque justifiée, LEAN_NUM_THREADS=1 ; respecter les accords 116 et 125. Ne pas confondre compilation ciblée et audit global.
- Préserver les rapports, pointeurs et journaux utiles dans temp/ ; ne supprimer que les fichiers connus et devenus inutiles.

## Navigation scientifique

- [THEOREMES.md](THEOREMES.md) : acquis, hypothèses, portée et limites scientifiques.
- [DEFINITIONS.md](DEFINITIONS.md) : conventions et distinctions conceptuelles.
- [BIBLIOGRAPHIE.md](BIBLIOGRAPHIE.md) : références, lectures effectives et appréciations critiques.
- [README.md](README.md) : présentation mathématique publique.
- Études et bilans : traçabilité détaillée dans Documentation/ETUDES et Documentation/BILANS.

## Situation documentaire

Architecture documentaire approuvée le 22 décembre 2026 et mise en œuvre sans nouveau lot scientifique. Les documents actifs remplissent les fonctions définies dans METHODOLOGIE.md. Les documents retirés sont conservés dans les archives locales et dans l’historique Git. La provenance des décisions figure dans [DECISIONS.md](Documentation/DECISIONS.md). La publication des modifications documentaires locales nécessite une autorisation explicite de l’utilisateur.

Mission028 publiée au lot 200 : documents actifs actualisés après certification. Écarts méthodologiques E1 et E2 : réemploi par exposition publique additive du lemme historique privé du triangle, plutôt que reconstruction prescrite. Limite L1 : reconstruction du résultat auxiliaire G2_exists_real_extension non compilée séparément. Registres probatoires dans temp/Mission028-P3. P3 approuvée et publication réalisée.

Mission029 : registres probatoires dans temp/Mission029-P3 et dans ~/TheorieLaboratoire/temp/Mission029-P2. Certification consolidée et comparaison patrimoniale favorables ; P3 approuvée le 27 décembre 2026. Publication autorisée ; push soumis à autorisation explicite distincte. Programme IX clôturé ; étude X.A approuvée, étapes X.A.1–X.A.3 intégrées.

Missions 030–032 : dossier probatoire local `temp/Missions030-031-032-P3`, rapport final et manifeste de 679 pièces. Réserves maintenues : traçabilité expérimentale initiale non rétroactive, comparaison structurelle distincte de l’équivalence formelle générale, confrontation bibliographique ciblée. P3 approuvée ; publication non encore autorisée.
