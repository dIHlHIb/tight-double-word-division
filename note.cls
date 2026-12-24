% note.cls: small self-contained article class.
% It needs only the LaTeX kernel, so the paper compiles with pdfLaTeX,
% XeLaTeX or LuaLaTeX. Replacing it by article.cls also works.
\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{note}[2026/12/24 plain article layout]
\ProcessOptions\relax
\renewcommand\normalsize{\@setfontsize\normalsize{11}{13.6}%
  \abovedisplayskip 7pt plus 2pt minus 3pt
  \belowdisplayskip \abovedisplayskip
  \abovedisplayshortskip 3pt plus 2pt
  \belowdisplayshortskip 5pt plus 2pt minus 2pt
  \let\@listi\@listI}
\newcommand\small{\@setfontsize\small{10}{12}}
\newcommand\footnotesize{\@setfontsize\footnotesize{9}{11}}
\newcommand\scriptsize{\@setfontsize\scriptsize{8}{9.5}}
\newcommand\large{\@setfontsize\large{12}{14.5}}
\newcommand\Large{\@setfontsize\Large{14}{18}}
\newcommand\LARGE{\@setfontsize\LARGE{17}{21}}
\setlength\paperwidth{210mm}\setlength\paperheight{297mm}
\setlength\textwidth{160mm}\setlength\textheight{238mm}
\setlength\oddsidemargin{-0.4mm}\setlength\evensidemargin{-0.4mm}
\setlength\topmargin{-12mm}\setlength\headheight{14pt}\setlength\headsep{16pt}
\setlength\footskip{28pt}\setlength\maxdepth{5pt}
\setlength\parindent{14pt}\setlength\parskip{1.5pt plus 1pt}
\setlength\arraycolsep{4pt}\setlength\tabcolsep{6pt}
\setlength\arrayrulewidth{.4pt}\setlength\doublerulesep{2pt}
\setlength\fboxsep{4pt}\setlength\fboxrule{.4pt}
\setlength\leftmargini{20pt}\setlength\leftmarginii{18pt}
\setlength\leftmargin{\leftmargini}\setlength\labelsep{5pt}
\setlength\labelwidth{15pt}\setlength\topsep{5pt plus 1pt}\setlength\partopsep{0pt}
\setlength\footnotesep{8pt}\setlength{\skip\footins}{10pt plus 3pt}
\setlength\columnsep{10pt}
\def\@listI{\leftmargin\leftmargini\topsep 3pt plus 1pt\parsep 1pt\itemsep 1.5pt}
\let\@listi\@listI
\def\@listii{\leftmargin\leftmarginii\topsep 2pt\parsep 0pt\itemsep 1pt}
\DeclareOldFontCommand{\rm}{\normalfont\rmfamily}{\mathrm}
\DeclareOldFontCommand{\bf}{\normalfont\bfseries}{\mathbf}
\DeclareOldFontCommand{\it}{\normalfont\itshape}{\mathit}
\DeclareOldFontCommand{\tt}{\normalfont\ttfamily}{\mathtt}
\newcounter{section}\newcounter{subsection}[section]
\renewcommand\thesection{\arabic{section}}
\renewcommand\thesubsection{\thesection.\arabic{subsection}}
\setcounter{secnumdepth}{2}
\newcommand\section{\@startsection{section}{1}{\z@}%
  {-14pt plus -3pt minus -2pt}{5pt plus 1pt}{\normalfont\large\bfseries}}
\newcommand\subsection{\@startsection{subsection}{2}{\z@}%
  {-9pt plus -2pt minus -1pt}{3pt}{\normalfont\normalsize\bfseries}}
\newcommand\paragraph{\@startsection{paragraph}{4}{\z@}%
  {5pt plus 1pt minus 1pt}{-.7em}{\normalfont\normalsize\bfseries}}
\renewcommand\theenumi{\arabic{enumi}}\newcommand\labelenumi{\theenumi.}
\renewcommand\theenumii{\alph{enumii}}\newcommand\labelenumii{(\theenumii)}
\newcommand\labelitemi{\textbullet}\newcommand\labelitemii{--}
\newcommand\maketitle{\thispagestyle{plain}\begingroup\parindent\z@
  {\LARGE\bfseries\raggedright\@title\par}\vskip 8pt
  {\large\@author\par}\vskip 3pt{\small\@date\par}\vskip 10pt\endgroup}
\newenvironment{abstract}{\par\small\noindent\textbf{Abstract.}\ \ignorespaces}%
  {\par\vskip 4pt}
\newcommand\refname{References}
\newenvironment{thebibliography}[1]{\section*{\refname}\small
  \list{\@biblabel{\@arabic\c@enumiv}}{\settowidth\labelwidth{\@biblabel{#1}}%
  \leftmargin\labelwidth\advance\leftmargin\labelsep\usecounter{enumiv}%
  \itemsep 2pt\parsep 0pt}\sloppy\clubpenalty4000\widowpenalty4000
  \sfcode`\.\@m}{\endlist}
\newcommand\newblock{\hskip .11em plus .33em minus .07em}
\def\ps@plain{\let\@mkboth\@gobbletwo\let\@oddhead\@empty\let\@evenhead\@empty
  \def\@oddfoot{\hfil\footnotesize\thepage\hfil}\let\@evenfoot\@oddfoot}
\newcommand\today{\ifcase\month\or January\or February\or March\or April\or May\or
  June\or July\or August\or September\or October\or November\or December\fi
  \space\number\day, \number\year}
\pagenumbering{arabic}\pagestyle{plain}\raggedbottom\normalsize
\endinput
