import GapCostructuredElementCorrespondences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCostructuredElementCorrespondences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCostructuredElementCorrespondences "article.tex" using GapCostructuredElementCorrespondences.Proofs
