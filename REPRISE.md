# Reprise — Théorie

## Situation scientifique et opérationnelle

Mission023 — IX.L.1 et I1 : 14/14 objectifs intégrés et compilés. Huit nouveaux modules, aucune modification Lean historique. Architecture Matroides approuvée et réalisée. Sélection historique conservée intégralement : 4040/4040 ; sélection nouvelle : 181 ; total : 4221. Verrou technique actualisé et validé. Certification consolidée réussie ; P3 approuvée. Publication autorisée, non encore effectuée.

Mission022 — IX.K.4 et certificat M7 : intégration achevée le 22 décembre 2026. 18/18 objectifs J1–J5, K1–K7, L1–L5 et M7 ; 158/158 correspondances expérimentales justifiées ; 156 nouvelles déclarations distinctes, dont 139 publiques et 17 privées. Sept nouveaux modules, quatre modules historiques adaptés. Compilation incrémentale sans avertissement. Certification consolidée officielle réussie.

Référence scientifique approuvée et publiée : lot 194, Mission022, commit df36a151dd90be672b4a93b1fef633fd56cfae7d. Publication confirmée sur GitHub et par l’utilisateur.

IX.K.4 : Jacobien intrinsèque, monodromie parfaite sous connexité, inverses réduit et généralisés rationnels, compatibilité avec les discriminants des coupures et des cycles, transferts, ordres et indices polaires, dualité d’incidence. Triangle M7 : cardinal et ordre trois, monodromie 2/3 modulo ℤ. Convention μ = b_N = −b_Λ. Les acquis discriminants de IX.K.3 sont maintenus.

IX.K.1–3 : patrimoine à conserver intégralement. Arbitrages antérieurs à conserver : E6 distingue minimum des coupures non vides et connectivité par arêtes ; F1 distingue réseau nul et facteurs indécomposables non nuls ; F6 traite les partitions séparatrices de circuits, identification matroïdale réalisée par Mission023 ; E3 concerne la parité des degrés indexés, non un parcours eulérien global ; B27 traite explicitement les ponts.

IX.K : 77/77 objectifs intégrés, certifiés et publiés ; orientation clôturée. IX.L : [étude 195](Documentation/ETUDES/ETUDE-195-IX-L.md), programme de 60 objectifs A–I approuvé le 23 décembre 2026 ; 13 IX.L.1, 14 IX.L.2, 14 IX.L.3, 14 IX.L.4 et 5 certificats. Résultats attendus distincts des acquis. Mission023 intégrée et certifiée sur IX.L.1 et I1 ; aucune mission suivante engagée. T15 et T16 demeurent des objectifs à long terme ; T16 ne se réduit pas à une énumération algorithmique.

Sources de suivi : [bilan 194](Documentation/BILANS/BILAN-194.md), [registre 194](Documentation/ETUDES/ETUDE-194-INTEGRATION.md), [bilan 193](Documentation/BILANS/BILAN-193.md), [registre historique 193](Documentation/ETUDES/ETUDE-193-INTEGRATION.md).

## Référence certificative

Dernier contrôle officiel 134b : 23 décembre 2026, 07:34:02 UTC. 435 modules, 4036 jobs Lake, 4221 déclarations sélectionnées, 7655 constantes distinctes inspectées. Aucun avertissement, axiome non usuel, anomalie ou divergence. 28 signalements d’origine et 63 redondances d’importation, qualifiés.

Rapport local : `temp/controle134-sdpkloib/rapport.json`.

SHA-256 : `83b8188e70804d048f207dd28b87745d4488befce872f5357824fab98119d731`.

Agrégat des sources certifiées : `cdbd46ba89e1a04b5b6dad94035f31e5e45fbe79acce61dd1bd8a2e1e7b3ceab`.

Conservation historique : 7412/7412 constantes intactes, 243 constantes supplémentaires. Aucune disparition ni modification historique de signature, type, nature, corps ou axiomes. Deux signalements supplémentaires d’origine sans divergence ; quatre imports redondants explicites conservés.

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
- Architecture : Fondations, Graphes, Matroides, Reseaux, Pavages, Interfaces, Constructions, Exemples, Certification. Correspondances historiques dans `Outils/Architecture161.json`. Ne pas relancer Migration161.py.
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

Lot documentaire 195 : étude IX.L conservée avec les lectures effectives et réserves, sans modification de METHODOLOGIE.md. Pas de LISTING à recréer. Référence scientifique 194 inchangée. Mission023 intégrée et certifiée localement ; P3 approuvée. Publication en préparation.
