# Reprise — Théorie

## Situation scientifique et opérationnelle

Mission021 — IX.K.3 et certificat M6 : intégration et certification achevées le 22 décembre 2026. Lot 193 approuvé en P3 le 22 décembre 2026. 18/18 objectifs G1–G6, H1–H6, I1–I5 et M6 ; 165/165 correspondances expérimentales ; 163/163 déclarations intégrées couvertes, dont 153 publiques et 10 privées, réparties dans six modules.

Référence scientifique approuvée : lot 193, Mission021, IX.K.3 et M6. Publication explicitement autorisée le 22 décembre 2026. La concordance du commit portant ce document avec origin/main établit sa publication effective. Référence scientifique précédente : lot 192, commit `08d47be17458d0eda6009b70abde209f44902540`.

IX.K.3 : réseaux duaux intrinsèques, bidualité, discriminants et conoyaux de Gram, accouplements symétriques bilinéaires non dégénérés à valeurs dans ℚ/ℤ, projections surjectives, quotient commun, identifications critiques et compatibilités des classes marquées. Distinguer anti-isométrie interne cycles–coupures et isométries sous dualité d’incidence. Rang nul couvert structurellement. Triangle M6 : cardinal et ordre trois, auto-accouplements 1/3 et 2/3 modulo les entiers.

IX.K.1 et IX.K.2 préservées intégralement. Arbitrages antérieurs à conserver : E6 distingue minimum des coupures non vides et connectivité par arêtes ; F1 distingue réseau nul et facteurs indécomposables non nuls ; F6 traite les partitions séparatrices de circuits, identification matroïdale générale différée à IX.L.2 ; E3 concerne la parité des degrés indexés, non un parcours eulérien global ; B27 traite explicitement les ponts.

IX.K.4 et IX.L non engagées. Le [programme scientifique approuvé](Documentation/PROGRAMME-IX-I-L.md) et l’[étude IX.K](Documentation/ETUDES/ETUDE-191-IX-K.md) définissent le cadre prévisionnel, sans autorisation automatique de nouvelles implantations. T15 et T16 demeurent des objectifs à long terme ; T16 ne se réduit pas à une énumération algorithmique.

Sources de suivi : [bilan 193](Documentation/BILANS/BILAN-193.md), [registre d’intégration 193](Documentation/ETUDES/ETUDE-193-INTEGRATION.md), [bilan historique 192](Documentation/BILANS/BILAN-192.md).

## Référence certificative

Dernier contrôle officiel 134b : 22 décembre 2026, 17:51:05 UTC. 420 modules, 3896 jobs Lake, 4038 déclarations de la sélection historique, 7190 constantes distinctes inspectées. Aucun avertissement, axiome non usuel, anomalie ou divergence. 24 signalements d’origine et 59 redondances d’importation qualifiés.

Rapport local : `temp/controle134-i79o4u5z/rapport.json`.

SHA-256 : `eaa60f2aa3efe31d695de0ddc78c1827f88aba180df0d165cc19631a438215af`.

Agrégat des sources certifiées : `6c3c465bcc3bae91eaca46ee1f90aafce64b73959c654025f7da2f32ee6929b6`.

Conservation historique : 6938/6938 constantes antérieures préservées, aucune disparition ni modification de signature, type, corps normalisé, nature ou axiomes ; 252 constantes nouvelles distinctes ; un changement d’attribution d’origine qualifié. Couverture nominative des 163 déclarations nouvelles confirmée, distincte de la sélection historique.

Le pointeur `temp/dernier-controle.json` identifie le rapport officiel. Les empreintes de ses pièces ont été vérifiées. L’outil officiel `Outils/theorie.py` propose les fonctions controle, etat, chercher, imports et diff. La fonction etat contrôle les empreintes sans relancer Lean.

Les écarts documentaires postérieurs à une certification doivent être distingués des écarts de sources scientifiques. Ne pas renouveler la certification sans motif probatoire.

## Mission, autorité et méthode

Formaliser en Lean/Mathlib les théories pertinentes pour les rectangles pavables par des carrés deux à deux différents ; développer une bibliothèque générale et réutilisable.

La mission originale et les règles applicables figurent dans [METHODOLOGIE.md](METHODOLOGIE.md). Les décisions humaines et leur statut figurent dans [DECISIONS.md](Documentation/DECISIONS.md). Les choix scientifiques substantiels et changements d’orientation requièrent l’accord de l’utilisateur. L’assistant conserve son devoir de critique et son autonomie technique ordinaire dans le cadre approuvé.

Distinguer les validations conceptuelle, mathématique et formelle. Consulter la littérature et Mathlib avant formalisation ; établir les hypothèses, les cas limites et les preuves mathématiques. Les sources Lean font autorité pour les énoncés exacts et les preuves. Consulter les documents de manière ciblée, sans reproduire les études, bilans et inventaires techniques.

## Environnement et contraintes opérationnelles

- WSL/Ubuntu, `~/Theorie`. Laboratoire distinct : `~/TheorieLaboratoire`. L’utilisateur seul exécute les commandes locales. Documentation française, identifiants Lean anglais.
- Mode Instantané ; aucun basculement volontaire vers un raisonnement supérieur sans accord formel préalable. Commandes locales sous Bash ; Python explicitement autorisé le 22 décembre 2026 pendant Mission021, utilisé pour les outils officiels et les traitements documentaires ciblés ; ni Codex, ni Work. LeanStream et LeanBridge abandonnés.
- Commandes numérotées sur une seule ligne, retour par `2>&1 | iconv -f UTF-8 -t UTF-16LE | clip.exe`. Vérifier les statuts réels ; interrompre les opérations dépendantes en cas d’échec ; utiliser grep et find plutôt que rg.
- Lean 4.33.1 ; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Aucun changement de version ni lake update sans accord. Préserver les dépendances partagées et le cache persistant `.lake/build`.
- Architecture : Fondations, Graphes, Reseaux, Pavages, Interfaces, Constructions, Exemples, Certification. Correspondances historiques dans `Outils/Architecture161.json`. Ne pas relancer Migration161.py.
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

Mission021 : P1, P2 et P3 acquises ; publication autorisée. Après confirmation de la concordance distante, attendre les instructions de l’utilisateur. IX.K.4 et IX.L non engagées.
