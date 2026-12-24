# Reprise — Théorie

## Situation scientifique et opérationnelle

Mission024 — IX.L.2 partielle et I2 : 9/9 objectifs intégrés, compilés et certifiés. C1–C6, D1–D2 et I2. Neuf nouveaux modules, aucune modification Lean historique. Sélection historique conservée : 4221/4221 ; sélection nouvelle : 188 ; total : 4409. Sens direct de la 2-isomorphie de Whitney, caractérisation des cocircuits non séparants et reconstruction d’incidence non orientée. Certificat I2 relié à la relation générale. P3 approuvée et publication autorisée.

Mission023 — IX.L.1 et I1 : 14/14 objectifs intégrés, certifiés et publiés. Architecture Matroides approuvée et réalisée. Construction native, transports, composantes, blocs, connexité et séparations. Certificat I1 de non-unicité graphique.

Référence scientifique approuvée et publiée : lot 195, Mission023, commit dfa3d66386a403823b7ac76ce735396ec41ae98e. Lot 196 certifié localement, P3 approuvée et publication autorisée.

IX.K.4 : Jacobien intrinsèque, monodromie parfaite sous connexité, inverses réduit et généralisés rationnels, compatibilité avec les discriminants des coupures et des cycles, transferts, ordres et indices polaires, dualité d’incidence. Triangle M7 : cardinal et ordre trois, monodromie 2/3 modulo ℤ. Convention μ = b_N = −b_Λ. Les acquis discriminants de IX.K.3 sont maintenus.

IX.K.1–3 : patrimoine à conserver intégralement. Arbitrages antérieurs à conserver : E6 distingue minimum des coupures non vides et connectivité par arêtes ; F1 distingue réseau nul et facteurs indécomposables non nuls ; F6 traite les partitions séparatrices de circuits, identification matroïdale réalisée par Mission023 ; E3 concerne la parité des degrés indexés, non un parcours eulérien global ; B27 traite explicitement les ponts.

IX.K : 77/77 objectifs intégrés, certifiés et publiés ; orientation clôturée. IX.L : [étude 195](Documentation/ETUDES/ETUDE-195-IX-L.md), 60 objectifs approuvés le 23 décembre 2026. Couverture locale : 23/60, dont 13/13 IX.L.1, 8/14 IX.L.2 et 2/5 certificats. D3–D8, IX.L.3–4 et les autres certificats restent différés. Aucune mission suivante engagée. T15 et T16 demeurent des objectifs à long terme ; T16 ne se réduit pas à une énumération algorithmique.

Sources de suivi : [bilan 196](Documentation/BILANS/BILAN-196.md), [bilan 195](Documentation/BILANS/BILAN-195.md), [bilan 194](Documentation/BILANS/BILAN-194.md), [registre 194](Documentation/ETUDES/ETUDE-194-INTEGRATION.md).

## Référence certificative

Dernier contrôle officiel 134b : 23 décembre 2026, 17:50:28 UTC. 444 modules, 4045 jobs Lake, 4409 déclarations sélectionnées, 7923 constantes distinctes inspectées. Aucun avertissement, axiome non usuel, anomalie ou divergence. 29 signalements d’origine et 65 redondances d’importation, qualifiés.

Rapport local : `temp/controle134-1cytst0v/rapport.json`.

SHA-256 : `77db6bd333307aa77c23873afe25edb471a2c84927a4267752a9e2c41d6ad3ac`.

Agrégat des sources certifiées : `efbc8abc55ba4d6f40323fd1a7f694dc21ebb4f87148073bea141e8277947c64`.

Conservation historique : 7655/7655 constantes intactes, 268 constantes supplémentaires. Aucune disparition ni modification historique. Un signalement supplémentaire d’origine avec types et corps identiques ; deux imports redondants explicites conservés. Verrou technique inchangé.

Le pointeur `temp/dernier-controle.json` identifie le rapport officiel. Les empreintes de ses pièces ont été vérifiées. L’outil officiel `Outils/theorie.py` propose les fonctions controle, etat, chercher, imports et diff. La fonction etat contrôle les empreintes sans relancer Lean.

Les écarts documentaires postérieurs à une certification doivent être distingués des écarts de sources scientifiques. Ne pas renouveler la certification sans motif probatoire.

## Mission, autorité et méthode

Formaliser en Lean/Mathlib les théories pertinentes pour les rectangles pavables par des carrés deux à deux différents ; développer une bibliothèque générale et réutilisable.

La mission originale et les règles applicables figurent dans [METHODOLOGIE.md](METHODOLOGIE.md). Les décisions humaines et leur statut figurent dans [DECISIONS.md](Documentation/DECISIONS.md). Les choix scientifiques substantiels et changements d’orientation requièrent l’accord de l’utilisateur. L’assistant conserve son devoir de critique et son autonomie technique ordinaire dans le cadre approuvé.

Distinguer les validations conceptuelle, mathématique et formelle. Consulter la littérature et Mathlib avant formalisation ; établir les hypothèses, les cas limites et les preuves mathématiques. Les sources Lean font autorité pour les énoncés exacts et les preuves. Consulter les documents de manière ciblée, sans reproduire les études, bilans et inventaires techniques.

## Environnement et contraintes opérationnelles

- WSL/Ubuntu, `~/Theorie`. Laboratoire distinct : `~/TheorieLaboratoire`. L’utilisateur seul exécute les commandes locales. Documentation française, identifiants Lean anglais.
- Mode Instantané exclusivement. Commandes locales sous Bash ; aucun nouveau script Python pour Mission024, invocation du dispositif officiel existant par python3 autorisée. Ni Codex, ni Work, ni LeanStream, ni LeanBridge.
- Commandes numérotées sur une seule ligne, retour par `2>&1 | iconv -f UTF-8 -t UTF-16LE | clip.exe`. Vérifier les statuts réels ; interrompre les opérations dépendantes en cas d’échec ; utiliser grep et find plutôt que rg.
- Lean 4.37.1 ; Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Aucun changement de version ni lake update sans accord. Préserver les dépendances partagées et le cache persistant `.lake/build`.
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

Lot 196 : actualisation scientifique et certificative des documents actifs, bilan 196 créé. Pas de LISTING à recréer. Les modifications documentaires postérieures au contrôle sont distinguées des sources certifiées. P3 approuvée et publication explicitement autorisée ; concordance distante à vérifier.
