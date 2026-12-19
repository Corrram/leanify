import GapNestedSubcategoryComponentValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNestedSubcategoryComponentValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNestedSubcategoryComponentValues "article.tex" using GapNestedSubcategoryComponentValues.Proofs
