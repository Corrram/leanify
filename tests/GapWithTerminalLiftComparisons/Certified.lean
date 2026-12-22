import GapWithTerminalLiftComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWithTerminalLiftComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWithTerminalLiftComparisons "article.tex" using GapWithTerminalLiftComparisons.Proofs
