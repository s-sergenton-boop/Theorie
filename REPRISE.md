# Reprise — Théorie

## Situation scientifique et opérationnelle

Mission022 — IX.K.4 et certificat M7 : intégration achevée le 22 décembre 2026. 18/18 objectifs J1–J5, K1–K7, L1–L5 et M7 ; 158/158 correspondances expérimentales justifiées ; 156 nouvelles déclarations distinctes, dont 139 publiques et 17 privées. Sept nouveaux modules, quatre modules historiques adaptés. Compilation incrémentale sans avertissement. Certification consolidée officielle réussie.

Référence scientifique approuvée : lot 194, Mission022. Référence publiée antérieure : lot 193, commit 76e58d1870ec34f70baf4e8d52237505bc9d140d. Publication du lot 194 explicitement autorisée le 22 décembre 2026.

IX.K.4 : Jacobien intrinsèque, monodromie parfaite sous connexité, inverses réduit et généralisés rationnels, compatibilité avec les discriminants des coupures et des cycles, transferts, ordres et indices polaires, dualité d’incidence. Triangle M7 : cardinal et ordre trois, monodromie 2/3 modulo ℤ. Convention μ = b_N = −b_Λ. Les acquis discriminants de IX.K.3 sont maintenus.

IX.K.1–3 : patrimoine à conserver intégralement. Arbitrages antérieurs à conserver : E6 distingue minimum des coupures non vides et connectivité par arêtes ; F1 distingue réseau nul et facteurs indécomposables non nuls ; F6 traite les partitions séparatrices de circuits, identification matroïdale générale différée à IX.L.2 ; E3 concerne la parité des degrés indexés, non un parcours eulérien global ; B27 traite explicitement les ponts.

IX.K : 77/77 objectifs intégrés, clôture officielle attendue. IX.L non engagée. Le [programme scientifique approuvé](Documentation/PROGRAMME-IX-I-L.md) et l’[étude IX.K](Documentation/ETUDES/ETUDE-191-IX-K.md) définissent le cadre prévisionnel, sans autorisation automatique de nouvelles implantations. T15 et T16 demeurent des objectifs à long terme ; T16 ne se réduit pas à une énumération algorithmique.

Sources de suivi : [bilan 194](Documentation/BILANS/BILAN-194.md), [registre 194](Documentation/ETUDES/ETUDE-194-INTEGRATION.md), [bilan 193](Documentation/BILANS/BILAN-193.md), [registre historique 193](Documentation/ETUDES/ETUDE-193-INTEGRATION.md).

## Référence certificative

Dernier contrôle officiel 134b : 22 décembre 2026, 20:03:29 UTC. 427 modules, 4023 jobs Lake, 4040 déclarations de la sélection historique, 7412 constantes distinctes inspectées. Aucun avertissement, axiome non usuel, anomalie ou divergence. 26 signalements d’origine et 59 redondances d’importation.

Rapport local : `temp/controle134-aabrb2vr/rapport.json`.

SHA-256 : `8dd43954dd1eb6cc6a68a896307fe561354e15e166a62389137748bd383361d0`.

Agrégat des sources certifiées : `eefec3b9a802f00a2fd54d99d330cd1efd2d15bf9d18712e942c49788072e8f7`.

Conservation historique : 7190/7190 constantes présentes, 222 constantes supplémentaires, aucune disparition ni modification de signature, type, nature ou axiomes. Deux déplacements de module et quatre variations de corps de preuves qualifiés. Couverture nominative 156/156, dont 139 publiques et 17 privées. Réserve technique L5 levée. Voir le registre 194.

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

Mission022 : P1, P2 et P3 acquises ; publication du lot 194 explicitement autorisée le 22 décembre 2026. Après confirmation de la concordance distante, IX.K officiellement close (77/77 objectifs). Attendre les instructions de l’utilisateur. IX.L non engagée.
