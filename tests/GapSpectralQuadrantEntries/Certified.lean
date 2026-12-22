import GapSpectralQuadrantEntries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpectralQuadrantEntries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpectralQuadrantEntries "article.tex" using GapSpectralQuadrantEntries.Proofs
