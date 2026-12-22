import GapMellinPairCorrections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMellinPairCorrections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMellinPairCorrections "article.tex" using GapMellinPairCorrections.Proofs
