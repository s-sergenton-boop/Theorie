# Reprise — IX.K.1 publiée ; clôture documentaire 191

## Situation actuelle

Référence scientifique approuvée : lot 191, Mission019,
IX.K.1, P1/P2/P3 acquises le 22 décembre 2026 au plus tard.
21/21 objectifs validés ; 272 déclarations expérimentales
préservées, 267 intégrées, 5 exclusions motivées.
Six nouveaux modules ; huit imports redondants conservés
avec approbation P3. Phase 5 achevée.
Phases 6.1 et 6.2 acquises ; publication autorisée.

Certification officielle 134b : 407 modules, 3875 jobs,
4038 déclarations de la sélection historique auditées,
6595 constantes distinctes inspectées, dont 386 nouvelles.
267/267 correspondances Mission019 résolues.
Aucun axiome non usuel détecté dans Mission019,
aucune anomalie ni divergence.
Rapport : temp/controle134-62kobsvj/rapport.json.
SHA256 d4224cf07245edde523235d12aa711a031333fdc31de333242cc41c50d671ec0.
[Bilan 191](Documentation/BILANS/BILAN-191.md),
[registre 191](Documentation/ETUDES/ETUDE-191-INTEGRATION.md).

Référence publiée antérieure : lot 190, commit
b179921267bf44b52c18d302d68c23869b6e4271.
Concordance origin/main confirmée le 22 décembre 2026.
[Bilan 190](Documentation/BILANS/BILAN-190.md),
[registre 190](Documentation/ETUDES/ETUDE-190-INTEGRATION.md).
Certification historique : temp/controle134-jfqrhrzd/rapport.json.
Origine ZMod.castHom.congr_simp historiquement signalée,
sans cause établie. Ne pas répéter la certification sans
motif probatoire.

[Programme IX.I–IX.L](Documentation/PROGRAMME-IX-I-L.md),
[étude IX.K](Documentation/ETUDES/ETUDE-191-IX-K.md).
77 objectifs A–M approuvés (18+18+17+17+7).
IX.K.1 achevée avec certificats associés.
IX.K.2–IX.K.4 et IX.L non engagées.
Réserve B27 lemme 3 : traiter explicitement les ponts,
même sans sommet de degré 1.
T15/T16 à long terme ; T16 non algorithmique.

## Mission et autorité
Formaliser en Lean/Mathlib les théories pertinentes pour les rectangles pavables par des carrés deux à deux différents ; bibliothèque générale, pas seulement énumération. Lire la mission originale et les directives dans [METHODOLOGIE.md](METHODOLOGIE.md), qui priment sur toute synthèse. L’utilisateur garantit et supervise le projet ; choix scientifiques substantiels et conventions soumis à son accord ; autonomie technique ordinaire, devoir de critique et signalement des erreurs. Voir [DECISIONS](Documentation/DECISIONS.md).

## Méthode et contraintes
Littérature avant formalisation : pages réellement lues, pistes distinctes, variantes et cas limites, API Mathlib verrouillée. Pas de conjecture ou définition tirée de simulations. Énoncés et preuves mathématiques avant Lean ; calcul exact des exemples. Trois validations distinctes, compilation ≠ adéquation. Relire hypothèses, quantificateurs, vacuité et fidélité ; aucun sorry ni axiome non usuel. Accord 125 : validité immédiatement, généralité selon pertinence, style groupé à la clôture, relecture scientifique, compilation et audit global, zéro avertissement projet sans désactivation de linter ni dégradation des énoncés ou de la lisibilité.

## Environnement et échanges
- WSL/Ubuntu, ~/Theorie ; laboratoire ~/TheorieLaboratoire. Utilisateur seul exécutant local ; documentation française, identifiants Lean anglais. Mandat actuel : Instant, sans escalade volontaire ; décomposer et demander arbitrage si nécessaire. Bash uniquement pour les nouvelles commandes locales, pas de nouveau script Python, Codex ou Work. Signaler les outils internes employés.
- Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Aucun lake update ni changement de versions sans accord. .lake/packages est un répertoire de liens individuels ; ne pas modifier/nettoyer les dépendances partagées. .lake/build cache local persistant ; Replayed = cache.
- Architecture 161 : Fondations, Graphes, Reseaux (GroupesCritiques), Pavages, Interfaces, Constructions, Exemples, Certification. [Plan](Documentation/ARCHITECTURE-161.md), [navigation](LISTING.md), Outils/Architecture161.json. Espaces de noms historiques conservés. Contrôle officiel : python3 Outils/theorie.py controle ; ne pas relancer Migration161.py.
- Verifier.sh : build incrémental par défaut ; --audit build + audit ; --check contrôle sans compiler ; --full reconstruction cache local ; --clean suppression du cache local uniquement. Axiomes autorisés : propext, Classical.choice, Quot.sound. Audit lit #print axioms + cinq noms de Basic ; sélection historique non exhaustive.
- Commandes Bash numérotées, fournir systématiquement la commande à exécuter. Retour par 2>&1 | iconv -f UTF-8 -t UTF-16LE | clip.exe. Vérifier les statuts réels, arrêter les opérations dépendantes en cas d’échec ; utiliser grep/find plutôt que rg.
- Lots 150–200 déclarations si pertinent, sans quota imposé. Regrouper les étapes compatibles ; compiler séquentiellement (LEAN_NUM_THREADS=1), poursuivre les indépendantes si échec, corriger ensemble, audit global unique après succès. Pas de nouvelle approbation par lemme. Build ciblé ≠ validation globale.
- temp : ne nettoyer que les fichiers connus, conserver LISTING et journaux utiles. LISTING succinct par répertoire de travail, hors dépendances externes. REPRISE strictement <10000 caractères, cible 6000–8000. METHODOLOGIE inchangée.

## Carte scientifique historique
A–V : pavages parfaits, rationalité, normalisation primitive, simplicité, réseaux indexés, dualité et cartes planes. Minimum parfait non trivial 9 ; 32×33 ordre9 et 112×112 ordre21 certifiés parfaits, primitifs et simples ; minimalité et unicité de 112×112 non établies. Hypothèses et limites dans THEOREMES et les registres thématiques.
VI : reconstruction électrique et géométrique indexée, sans bijection générale ([bilan 127](Documentation/BILANS/BILAN-127.md)). VII : rapport rationnel positif, existence parfaite non triviale et évitement des tailles prescrites, sans classification des ordres ni simplicité ([bilan 132](Documentation/BILANS/BILAN-132.md)).

## Acquis IX
- IX.E : k=m PGCD(w,h), τ=mw, F=mh ; dénominateurs exacts, groupe critique, index m, Smith, quotient polaire invariant par complétion, ordre w+h ; cycles/coupures entiers et dualité. [Bilan 153](Documentation/BILANS/BILAN-153.md).
- IX.G : naturalité et dualité marquées, quotients polaires communs (ZMod 2,336,1), réorientation, changement de sol, réindexation ; pas d’indépendance générale de présentation. [Bilan 159](Documentation/BILANS/BILAN-159.md).
- IX.H : rang graphique, bases, suppression-contraction, Tutte et dualité. [Bilan 169](Documentation/BILANS/BILAN-169.md).
- IX.I : transferts Z, transpedances A=τZ, formes bilinéaires, indépendance du sol, Woodbury, rang un, contraction, mineurs d’ordre deux. PGCD intrinsèque m des |J|, dénominateur exact τ/m, index polaire m ; k=PGCD(τ,F)=m*d, k|m², d|m. B02 6.16–6.21 sous exclusions explicites ; triangle de complexité 3 impose de qualifier 6.21. [Bilan 183](Documentation/BILANS/BILAN-183.md).
- IX.J.1 : 58/58 objectifs, transferts pondérés ; [bilan 185](Documentation/BILANS/BILAN-185.md). IX.J.2 : arbres et forêts pondérés, mineurs principaux, [bilan 187](Documentation/BILANS/BILAN-187.md).
- IX.J.3 : Chaiken pondéré non dirigé sur anneau commutatif quelconque, sans positivité, connexité ou inversibilité requises pour le théorème général. Cofacteurs forestiers, inverse totalisé, critère d’inversibilité, transferts, séparation indépendante de l’ancrage. Les interprétations physiques conservent leurs hypothèses. Certificats directs distincts des spécialisations. Cas dirigé général différé.

- IX.J.4 : Burton–Pemantle, matrices Z, Y = CZ et P = DZD, projections et espaces, preuve polynomiale multivariée, mineurs principaux, identité entière uniforme, prescriptions mixtes, conséquences structurelles et six certificats exacts. Portées H7, J5, J7 et K7 précisées dans l’étude 190 ; certification acquise, P3 acquise.

Navigation : [THEOREMES](THEOREMES.md), [DEFINITIONS](DEFINITIONS.md), [BIBLIOGRAPHIE](BIBLIOGRAPHIE.md), [état de référence](Documentation/ETAT-REFERENCE.md), [reprise historique 159](Documentation/REPRISE-159.md).


## Approbation P3 — Mission019 — lot 191

Décision consignée le 22 décembre 2026.
Préparer le périmètre Git et le dossier de publication.
À ce stade, il fallait attendre l'autorisation humaine avant commit
et push. Aucun développement scientifique supplémentaire.

## Autorisation de publication — Mission019 — lot 191

Autorisation acquise le 22 décembre 2026.
Périmètre approuvé : 18 fichiers.
Phase 6.1 achevée ; phase 6.2 acquise.
Phase 6.3 autorisée sur origin/main.
Commit, push et concordance scientifique acquis.
Aucune anticipation de IX.K.2–IX.K.4.

## Publication effective — Mission019 — lot 191

Lot 191 publié le 22 décembre 2026 à 01:14:41 UTC.
Commit scientifique :
a862093be81d9f6ce37945c8e2ae92c601bada0c.
Concordance origin/main vérifiée.
407 sources certifiées intactes.
Justificatif : temp/mission019-159-t8BHJcJR/publication-191.txt.
Clôture documentaire distincte du commit scientifique.
IX.K.2–IX.K.4 et IX.L non engagées.
