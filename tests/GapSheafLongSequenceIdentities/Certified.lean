import GapSheafLongSequenceIdentities.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSheafLongSequenceIdentities.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSheafLongSequenceIdentities "article.tex" using GapSheafLongSequenceIdentities.Proofs
