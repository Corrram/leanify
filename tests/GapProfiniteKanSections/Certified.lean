import GapProfiniteKanSections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapProfiniteKanSections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapProfiniteKanSections "article.tex" using GapProfiniteKanSections.Proofs
