import GapGaloisQuotientTerminalityValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGaloisQuotientTerminalityValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGaloisQuotientTerminalityValues "article.tex" using GapGaloisQuotientTerminalityValues.Proofs
