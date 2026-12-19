import GapLinearSequenceSplittings.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLinearSequenceSplittings.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLinearSequenceSplittings "article.tex" using GapLinearSequenceSplittings.Proofs
