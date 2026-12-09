# Development history removed from the technical report (v0.1.1 publication)

This file holds development-history material removed from `docs/paper/entelia-machine-paper.tex` for the v0.1.1 publication, verbatim LaTeX source.

## Front matter: reference artifact and revision history

```latex
\vspace{4pt}
\noindent\small\textbf{Reference artifact.} Formal Specification v0.1.1 (December 9, 2026), the first version covering the Foundations through Entelia-SEL; source tag \href{https://github.com/adventibus/entelia-formal/tree/v0.1.1}{\texttt{v0.1.1}} (Appendix~\ref{app:repro}). Version 0.1.0 (December 8, 2026) covered the Foundations through Entelia-Core. The source specifications and Lean developments are normative. This report is an explanatory synthesis: it introduces no definition, theorem or hypothesis of its own, and every result it states is cited with its specification label and Lean declaration.

\vspace{2pt}
\noindent\textbf{Revision history.}\\
\begin{tabularx}{\linewidth}{@{}l Y@{}}
Revision 1 & December 8, 2026: first explanatory report on v0.1.0.\\
Revision 2 & December 8, 2026: restructured after review: problem statement and contributions; guarantee levels; theorem statements with hypotheses; end-to-end example; verification status and reproduction guide; consolidated guarantees and assumptions; related work; notation, abbreviations and operation appendices.\\
Revision 3 & December 8, 2026: design goals of the project; theoretical background, related work and positioning, with a comparison of execution systems.\\
Revision 4 & December 8, 2026: motivation and target environments; language-independent execution and levels of worker conformance; dimensions of reliability; three histories; shared machine versus shared engine; properties relevant to resource-bounded realizations; an illustrative agent application; licences and execution interfaces in the comparison; precision corrections on applicability, replay scope, nondeterministic results and journal compaction.\\
Revision 5 & December 8, 2026: abstract states the project's purpose; precision corrections on closing a channel in the agent example, the scope of replay versus the restore generation, applicability versus commit, removal of executors by restore, interchangeable workers, and worker registration versus Core registration.\\
Revision 6 & December 9, 2026: describes v0.1.1; the Standard Executor Library in scope: new Section~\ref{sec:sel}; abstract, introduction, contributions, model hierarchy, agent application, verification status, guarantees and appendices updated accordingly.\\
\end{tabularx}\normalsize
```

## Section 12.4: reproducibility and the semantic audit

```latex
\subsection{Reproducibility and the semantic audit}
The release notes \cite{release} and the recorded audits \cite{audit} report a successful build, an axiom audit with only \id{propext} and \id{Quot.sound}, successful kernel checking with \id{leanchecker}, and no \id{sorry}, \id{admit} or \id{axiom} in the library. Appendix~\ref{app:repro} gives the commands to reproduce these four checks from the pinned commit.  For v0.1.1 the build has 164 jobs and \texttt{Checks.lean} prints 790 axiom reports.

The semantic audit compares the 7,519 constants of the library before and after the naming refactor that preceded the release (excluding five approved removals): kind, elaborated type, definition body, inductive data and axiom dependencies, with documented normalizations of generated names; proof terms are not compared. It found no missing, additional or differing constant. It is evidence that the refactor preserved the meaning of every statement. It is not a measure of the size or adequacy of the verification, and not a validation of the model against its purpose.

Version 0.1.1 adds SEL and consolidates the formalization: declarations found redundant, obsolete or subsumed are removed and others simplified, each removal recorded with the retained result that implies it. The same audit method compares the library before and after the consolidation: every retained constant keeps its kind, elaborated type, definition body and axioms under the recorded name map. Of 22{,}182 constants at the integrated SEL tree, 70 SEL declarations are removed (redundant lemmas with an identical retained statement, a run theorem restating a Core run's, and unused helpers; \texttt{reports/v0.1.1/lean-consolidation.md} gives the reason and the retained result for each), 31 per-run copies of two run facts are replaced by one shared module, and one run namespace follows its module name. The comparison finds 22{,}092 constants after, no differing retained constant, 23 missing compiler-generated auxiliaries of removed declarations and 3 new constants (the two shared run facts and an auxiliary).
The lower models, Foundations through Entelia-Core, are unchanged from v0.1.0.
```

## Appendix E, item 4: semantic audit reproduction

```latex
\item The semantic audit of the naming refactor rebuilds the pre-refactor commit in a temporary worktree and compares the two libraries (about the time of two full builds):
\begin{verbatim}
reports/naming/audit/audit.sh
\end{verbatim}
Expected: \texttt{before 7519 after 7519 missing 0 new 0 differing 0}, exit status 0, as recorded in \texttt{reports/naming/audit/result.txt}. For the v0.1.1 consolidation: dump the tree at \texttt{476b37d} and at the release with \texttt{reports/naming/audit/Dump.lean}, then run \texttt{compare.py} with \texttt{reports/v0.1.1/\{name-map,module-map,removed\}.json}; expected \texttt{before 22112 after 22092 missing 23 new 3 differing 0}, the missing and new constants being exactly those listed in \texttt{reports/v0.1.1/audit-result.txt}.
```

## Bibliography: release notes and audit entries

```latex
\bibitem{release} Entelia Formal Specification. \emph{Release Notes 0.1.1}, December 9, 2026. \src{docs/releases/0.1.1.md}{Pinned source}; \emph{Release Notes 0.1.0}, December 8, 2026. \src{docs/releases/0.1.0.md}{Pinned source}.
\bibitem{audit} Entelia Formal Specification. \emph{Semantic Audit of the Naming Refactor} (v0.1.0) and of the v0.1.1 consolidation, 2026. \src{reports/naming/audit/README.md}{Method and scripts}; \src{reports/naming/audit/result.txt}{recorded result}.
```
